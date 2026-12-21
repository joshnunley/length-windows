import Flow.Window

/-! Projected three-CNF predicates for the block-length construction. -/

namespace FullCuts
open Finset Function
noncomputable section

variable {A : Type}

abbrev Literal (A : Type) := A × Bool
abbrev Disj (A : Type) := Fin 3 → Literal A
abbrev Formula (A : Type) := List (Disj A)

def Ballot (m r x : ℕ) (b : Bool) : Prop :=
  x ≤ m ∧ if b then r ≤ x else x+r ≤ m

theorem build_ballot (u : A) (l : Literal A) :
    Built 2 (fun m x => Ballot m (x u) (x l.1) l.2) := by
  rcases l with ⟨a,b⟩
  cases b
  · let c : A ⊕ Unit := .inr ()
    apply (Built.hide (build_sum (.inl a) (.inl u) c)).congr
    intro m x
    simp only [Ballot,c,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,ite_false]
    exact ⟨by rintro ⟨y,hy⟩; omega,fun h => ⟨fun _ => x a+x u,by dsimp; omega⟩⟩
  apply (build_le u a).congr
  intro m x; simp [Ballot,and_comm]

def Scores (c : Disj A) (m : ℕ) (x : A → ℕ) : Prop :=
  ∃ y : Fin 3 → ℕ, (∀ i, Ballot m (y i) (x (c i).1) (c i).2) ∧
    y 0 + y 1 + y 2 = m

theorem build_disj (c : Disj A) : Built 7 (Scores c) := by
  let a (i) : A ⊕ Fin 3 := .inr i
  let l (i) : Literal (A ⊕ Fin 3) := (.inl (c i).1,(c i).2)
  have h := (((build_ballot (a 0) (l 0)).both (build_ballot (a 1) (l 1))).both
    (build_ballot (a 2) (l 2))).both (Built.atom (.three (a 0) (a 1) (a 2)))
  apply (Built.hide h).congr
  intro m x
  simp only [a,l,Clause.run,Sum.elim_inr,Sum.elim_inl,Scores,Fin.forall_fin_succ,
    Fin.succ_zero_eq_one,Fin.succ_one_eq_two,and_assoc,true_and,IsEmpty.forall_iff]

def Checks (f : Formula A) (m : ℕ) (x : A → ℕ) : Prop := ∀ c ∈ f, Scores c m x

theorem build_formula (f : Formula A) : Built (7*f.length) (Checks f) := by
  induction f with
  | nil =>
    refine ⟨Unit,[],le_rfl,?_⟩
    simp [Valid,Checks]
  | cons c f ih =>
    refine (((build_disj c).both ih).relax (by simp;omega)).congr ?_
    intro m x
    simp [Checks]

def Satisfies (f : Formula A) (w : A → Bool) : Prop :=
  ∀ c ∈ f, ∃ i, w (c i).1 = (c i).2

theorem Ballot.sound {r x : ℕ} {b : Bool} (h : Ballot 1 r x b) (hr : 0 < r) :
    decide (x = 1) = b := by
  cases b <;> simp [Ballot] at * <;> omega

theorem Checks.sound {f : Formula A} {x} (h : Checks f 1 x) :
    Satisfies f (fun a => decide (x a = 1)) := by
  intro c hc
  obtain ⟨y,hy,he⟩ := h c hc
  have hp : ∃ i, 0 < y i := by
    by_contra! he'
    have h0 := he' 0
    have h1 := he' 1
    have h2 := he' 2
    omega
  obtain ⟨i,hi⟩ := hp
  exact ⟨i,(hy i).sound hi⟩

theorem Satisfies.checks {f : Formula A} {w} (h : Satisfies f w) :
    Checks f 1 (fun a => (w a).toNat) := by
  intro c hc
  obtain ⟨i,hi⟩ := h c hc
  refine ⟨fun j => if i = j then 1 else 0,?_,?_⟩
  · intro j
    dsimp only
    by_cases e : i = j
    · subst j
      rw [hi]; cases (c i).2 <;> simp [Ballot]
    cases w (c j).1 <;> cases (c j).2 <;> simp [Ballot,e]
  fin_cases i <;> decide

def SatWindow (f : Formula A) (t : List A) (N R m : ℕ) : Prop :=
  m = 0 ∨ R ≤ m ∨ ∃ w, Satisfies f w ∧ m = N + digits (fun a => (w a).toNat) t

theorem digits_eq {x y : A → ℕ} {t} (h : ∀ a ∈ t, x a = y a) :
    digits x t = digits y t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [List.forall_mem_cons] at h
    simp [digits,h.1,ih h.2]

def satCost (f : Formula A) (t : List A) (N R : ℕ) :=
  66 * (28*f.length + 6*t.length + cost N + cost R + 17) + 6

theorem sat_window (f : Formula A) (t : List A) {N R : ℕ} (hn : 0 < N)
    (hr : 0 < R) (hR : R ≤ 2*N) :
    Represents (SatWindow f t N R) (satCost f t N R) := by
  obtain ⟨T,s,hs,h⟩ := build_formula f
  have hrp := window s (t.map Sum.inl) hn hr hR
  have hb : 66 * (windowCost s (t.map Sum.inl) N R + 1) + 6 ≤ satCost f t N R := by
    simp only [windowCost,satCost,List.length_map]; omega
  suffices Represents (SatWindow f t N R) (66 * (windowCost s (t.map Sum.inl) N R + 1) + 6) by
    obtain ⟨V,W,hV,hW,L,hu,hl,he,hd,hs,hb',hg⟩ := this
    exact ⟨V,W,hV,hW,L,hu,hl,he,hd,hs,hb'.trans hb,hg⟩
  apply hrp.iff
  intro m
  simp only [SatWindow,Window,List.forall_mem_map,digits_map]
  apply or_congr_right
  apply or_congr_right
  constructor
  · rintro ⟨x,hx,ht,he⟩
    have e : Checks f 1 (x ∘ Sum.inl) := by
      apply (h _ _).mpr
      refine ⟨x ∘ Sum.inr,?_⟩
      rwa [show Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x from by funext u; cases u <;> rfl]
    refine ⟨_,e.sound,he.trans (congrArg (N + ·) (digits_eq ?_))⟩
    intro a ha
    have hu := ht a ha
    simp only [comp_apply]
    by_cases h₁ : x (Sum.inl a) = 1
    · simp [h₁]
    simp [h₁];omega
  rintro ⟨w,hw,he⟩
  obtain ⟨y,hy⟩ := (h _ _).mp hw.checks
  refine ⟨_,hy,?_,he⟩
  intro a _
  cases hw' : w a <;> simp [hw']

#print axioms sat_window

def readBits (w : A → Bool) (t : List A) := digits (fun a => (w a).toNat) t

theorem readBits_lt (w : A → Bool) (t : List A) : readBits w t < 2 ^ t.length := by
  induction t with
  | nil => simp [readBits,digits]
  | cons i t ih =>
    unfold readBits at *
    rw [digits,List.length_cons,pow_succ]
    cases w i <;> simp <;> omega

theorem readBits_exact {x y : A → Bool} {t : List A} (h : readBits x t = readBits y t) :
    ∀ a ∈ t, x a = y a := by
  induction t with
  | nil => simp
  | cons i t ih =>
    change 2 * readBits x t + (x i).toNat = 2 * readBits y t + (y i).toNat at h
    have hh : x i = y i := by
      cases hx : x i <;> cases hy : y i <;> simp [hx,hy] at * <;> omega
    rw [hh] at h
    exact List.forall_mem_cons.mpr ⟨hh,ih (by omega)⟩

theorem readBits_onto (t : List A) (ht : t.Nodup) {n : ℕ} (hn : n < 2 ^ t.length) :
    ∃ w : A → Bool, readBits w t = n := by
  classical
  induction t generalizing n with
  | nil =>
    simp at hn
    exact ⟨fun _ => false,hn.symm⟩
  | cons i t ih =>
    rw [List.nodup_cons] at ht
    rw [List.length_cons,pow_succ] at hn
    obtain ⟨y,hy⟩ := ih ht.2 (n:=n/2) (by omega)
    let x := update y i (decide (n%2 = 1))
    have he : readBits x t = readBits y t := by
      apply digits_eq
      intro a ha
      have hh : a ≠ i := by rintro rfl; exact ht.1 ha
      simp [x,hh]
    refine ⟨x,?_⟩
    change 2 * readBits x t + (x i).toNat = n
    rw [he,hy,show x i = decide (n%2 = 1) from update_self _ _ _]
    by_cases h : n%2 = 1 <;> simp [h] <;> omega

/-- The common threshold question contains the universal-existential
quantifier pattern of Boolean formulas. The variables listed in t are
universal, and all remaining variables are existential. -/
def ProjectedTotal (f : Formula A) (t : List A) : Prop :=
  ∀ x : A → Bool, ∃ y : A → Bool, Satisfies f y ∧ ∀ i ∈ t, x i = y i

theorem at_input (f : Formula A) (t : List A) (x : A → Bool) :
    SatWindow f t (2 ^ t.length) (2 * 2 ^ t.length) (2 ^ t.length + readBits x t) ↔
      ∃ y, Satisfies f y ∧ ∀ i ∈ t, x i = y i := by
  have hlt := readBits_lt x t
  constructor
  · rintro (h|h|⟨y,hy,he⟩)
    · omega
    · omega
    exact ⟨y,hy,readBits_exact (Nat.add_left_cancel he)⟩
  rintro ⟨y,hy,he⟩
  refine Or.inr (Or.inr ⟨y,hy,congrArg (_ + ·) (digits_eq ?_)⟩)
  intro a ha
  rw [he a ha]

theorem threshold_iff (f : Formula A) {t : List A} (ht : t.Nodup) :
    (∀ m, 2 ^ t.length ≤ m → SatWindow f t (2 ^ t.length) (2 * 2 ^ t.length) m) ↔
    ProjectedTotal f t := by
  constructor
  · intro h x
    exact (at_input f t x).mp (h _ (Nat.le_add_right _ _))
  intro h m hm
  by_cases e : 2*2^t.length ≤ m
  · exact Or.inr (Or.inl e)
  obtain ⟨x,hx⟩ := readBits_onto t ht (n:=m-2^t.length) (by omega)
  have he := (at_input f t x).mpr (h x)
  rwa [hx,Nat.add_sub_of_le hm] at he

#print axioms at_input
#print axioms threshold_iff

theorem network_threshold (f : Formula A) {t : List A} (ht : t.Nodup) :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (L : Layers V Hue W),
      Wiring.Unit L ∧ Balanced L ∧ 0 < Fintype.card V ∧
      (∀ i, L.d i = Fintype.card V) ∧ (∀ v, ∑ i, L.R v i = 3) ∧
      Fintype.card V + Fintype.card W + 6 ≤ 66 * (28*f.length + 14*t.length + 25) + 6 ∧
      (∀ m, 0 < m → m < 2^t.length → ¬ Achieves L m) ∧
      (∀ m, 2 * 2^t.length ≤ m → Achieves L m) ∧
      (∀ x, Achieves L (2^t.length + readBits x t) ↔
        ∃ y, Satisfies f y ∧ ∀ i ∈ t, x i = y i) ∧
      ((∀ m, 2^t.length ≤ m → Achieves L m) ↔ ProjectedTotal f t) := by
  have p := sat_window f t (N:=2^t.length) (R:=2*2^t.length)
    (by positivity) (by positivity) le_rfl
  have hc : satCost f t (2^t.length) (2*2^t.length) = 66 * (28*f.length + 14*t.length + 25) + 6 := by
    rw [show 2*2^t.length = 2^(t.length+1) by rw [pow_succ,mul_comm]]
    simp only [satCost,cost,Nat.log2_eq_log_two,Nat.log_pow (by decide : 1 < 2)]
    ring
  rw [hc] at p
  obtain ⟨V,W,hV,hW,L,hu,hl,hp,hd,hr,hb,he⟩ := p
  refine ⟨V,W,hV,hW,L,hu,hl,hp,hd,hr,hb,?_,fun _ hm => (he _).mpr (Or.inr (Or.inl hm)),
    fun x => (he _).trans (at_input f t x),?_⟩
  · intro m h₀ hm h
    rcases (he _).mp h with h|h|⟨_,_,e⟩ <;> omega
  simp only [he,threshold_iff f ht]

#print axioms network_threshold

end
end FullCuts
