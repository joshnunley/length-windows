import Flow.Program
import Flow.Decisions

/-! Boolean windows at bounded pathwidth. One integer stores the whole assignment. Every
clause reads its digits again from high to low and keeps only the digits it needs. -/

namespace FullCuts
open Finset Function
noncomputable section
open scoped Classical

variable {A : Type}

/-- The state between two reads: the scale and the stored word. -/
abbrev Word := Fin 2

/-- The state during a read: the word state and four partial expansions. -/
abbrev Scan := Word ⊕ Fin 4

/-- The entries of a list with a property. -/
def keep (s : A → Prop) (l : List A) : List A := l.filter s

theorem keep_nil (s : A → Prop) : keep s [] = [] := rfl

theorem keep_cons (s : A → Prop) (a : A) (l : List A) :
    keep s (a :: l) = if s a then a :: keep s l else keep s l := by
  simp only [keep,List.filter_cons,decide_eq_true_eq]

theorem mem_keep {s : A → Prop} {a : A} {l : List A} : a ∈ keep s l ↔ a ∈ l ∧ s a := by
  simp [keep]

theorem keep_congr {s s' : A → Prop} {l : List A} (h : ∀ a ∈ l, s a ↔ s' a) :
    keep s l = keep s' l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    rw [keep_cons,keep_cons,ih h.2]
    simp only [h.1]

theorem keep_all {s : A → Prop} {l : List A} (h : ∀ a ∈ l, s a) : keep s l = l :=
  List.filter_eq_self.mpr fun a ha => decide_eq_true (h a ha)

theorem keep_none {s : A → Prop} {l : List A} (h : ∀ a ∈ l, ¬ s a) : keep s l = [] :=
  List.filter_eq_nil_iff.mpr fun a ha => by simpa using h a ha

/-- Digits of a word listed in `l`, with four selections of positions read out. -/
def Read (sel : Fin 4 → A → Prop) (l : List A) (m : ℕ) (x : Word → ℕ) (y : Scan → ℕ) : Prop :=
  (∀ i, y (.inl i) = x i ∧ y (.inl i) ≤ m) ∧ ∃ v : A → ℕ, (∀ a ∈ l, v a ≤ x 0) ∧
    ∀ k, y (.inr k) = digits v (keep (sel k) l) ∧ y (.inr k) ≤ m

theorem digits_filter_le (v : A → ℕ) (s : A → Prop) (l : List A) :
    digits v (keep s l) ≤ digits v l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [keep_cons]
    split_ifs
    · simp only [digits]; omega
    simp only [digits]; omega

theorem digits_filter_cons_le (v : A → ℕ) (s : A → Prop) (a : A) (l : List A) :
    digits v (keep s l) ≤ digits v (keep s (a :: l)) := by
  rw [keep_cons]
  split_ifs
  · simp only [digits]; omega
  exact le_rfl

theorem read_step (sel : Fin 4 → A → Prop) (l : List A) (hl : l.Nodup) :
    Step (22 * l.length + 12) 116 (Read sel l) := by
  induction l with
  | nil =>
    have h₁ := Built.all (univ : Finset Word) (fun _ => 2)
      (p:=fun i m (x : Word ⊕ Scan → ℕ) =>
        x (.inr (.inl i)) = x (.inl i) ∧ x (.inr (.inl i)) ≤ m) fun i _ => build_equal _ _
    have h₂ := Built.all (univ : Finset (Fin 4)) (fun _ => 2)
      (p:=fun k _ (x : Word ⊕ Scan → ℕ) => x (.inr (.inr k)) = 0) fun k _ => build_zero _
    refine ((h₁.both h₂).step.relax (by simp) (by simp)).congr fun m x y => ?_
    simp only [mem_univ,forall_const,Sum.elim_inl,Sum.elim_inr,Read,List.not_mem_nil,
      IsEmpty.forall_iff,keep_nil,digits,exists_const,implies_true]
    refine and_congr_right fun _ => (true_and _).symm ▸ forall_congr' fun k => ?_
    omega
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    let v : (Scan ⊕ Scan) ⊕ Unit := .inr ()
    have h₁ := Built.all (univ : Finset Word) (fun _ => 2)
      (p:=fun i m (x : (Scan ⊕ Scan) ⊕ Unit → ℕ) =>
        x (.inl (.inr (.inl i))) = x (.inl (.inl (.inl i))) ∧ x (.inl (.inr (.inl i))) ≤ m)
      fun i _ => build_equal _ _
    have h₂ := build_le v (.inl (.inl (.inl 0)))
    have h₃ := Built.all (univ : Finset (Fin 4)) (fun _ => 4)
      (p:=fun k m (x : (Scan ⊕ Scan) ⊕ Unit → ℕ) => x (.inl (.inr (.inr k))) =
        (if sel k a then 2 * x (.inl (.inl (.inr k))) + x v else x (.inl (.inl (.inr k)))) ∧
        x (.inl (.inr (.inr k))) ≤ m) fun k _ => by
      by_cases h : sel k a
      · refine (build_bit v (.inl (.inl (.inr k))) (.inl (.inr (.inr k))) 1 (by decide)).congr
          fun m x => ?_
        simp only [h,ite_true,one_mul]
      refine ((build_equal (.inl (.inl (.inr k))) (.inl (.inr (.inr k)))).relax
        (by decide)).congr fun m x => ?_
      simp only [h,ite_false]
    have h := (Built.hide ((h₁.both h₂).both h₃)).step
    refine (((ih hl.2).comp (h.relax (n':=22) (by simp) (by simp))).relax
      (by rw [List.length_cons]; omega) le_rfl).congr fun m x y => ?_
    simp only [mem_univ,forall_const,Sum.elim_inl,Sum.elim_inr,v]
    constructor
    · rintro ⟨u,⟨hu,p,hp,hk⟩,z,⟨h₁,h₂,-⟩,h₃⟩
      have hz : z () ≤ x 0 := h₂.trans (hu 0).1.le
      have hd (s : A → Prop) : digits (update p a (z ())) (keep s l) =
          digits p (keep s l) := digits_eq fun b hb => update_of_ne
            (by rintro rfl; exact hl.1 (mem_keep.mp hb).1) _ _
      refine ⟨fun i => ⟨(h₁ i).1.trans (hu i).1,(h₁ i).2⟩,update p a (z ()),?_,fun k => ?_⟩
      · rw [List.forall_mem_cons,update_self]
        refine ⟨hz,fun b hb => ?_⟩
        rw [update_of_ne (by rintro rfl; exact hl.1 hb)]
        exact hp b hb
      refine ⟨(h₃ k).1.trans ?_,(h₃ k).2⟩
      rw [(hk k).1,keep_cons]
      by_cases hs : sel k a
      · simp only [hs,ite_true,digits,update_self,hd]
      simp only [hs,ite_false,hd]
    rintro ⟨h₁,p,hp,hk⟩
    rw [List.forall_mem_cons] at hp
    refine ⟨Sum.elim x fun k => digits p (keep (sel k) l),⟨fun i => ⟨rfl,?_⟩,p,hp.2,
      fun k => ⟨rfl,?_⟩⟩,fun _ => p a,⟨h₁,hp.1,?_⟩,fun k => ⟨?_,(hk k).2⟩⟩
    · exact (h₁ i).1.ge.trans (h₁ i).2
    · exact (digits_filter_cons_le p (sel k) a l).trans ((hk k).1 ▸ (hk k).2)
    · exact (h₁ 0).1.ge.trans (h₁ 0).2
    rw [(hk k).1,keep_cons]
    by_cases hs : sel k a
    · simp only [hs,ite_true,digits,Sum.elim_inr]
    simp only [hs,ite_false,Sum.elim_inr]

/-- Some digits below the scale spell the word and satisfy the scaled clause. -/
def Reads (l : List A) (z w : ℕ) (c : Disj A) : Prop :=
  ∃ v : A → ℕ, (∀ a ∈ l, v a ≤ z) ∧ w = digits v l ∧ Scores c z v

theorem digits_single (v : A → ℕ) {l : List A} (hl : l.Nodup) {a : A} (ha : a ∈ l) :
    digits v (keep (· = a) l) = v a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    rw [keep_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · rw [ite_eq_left rfl,keep_none fun b hb => by rintro rfl; exact hl.1 hb]
      simp [digits]
    rw [ite_eq_right (by rintro rfl; exact hl.1 h)]
    exact ih hl.2 h

/-- One clause: read the digits, compare with the word, and test the clause at the scale. -/
theorem clause_step (l : List A) (hl : l.Nodup) (c : Disj A) (hc : ∀ i, (c i).1 ∈ l) :
    Step (22 * l.length + 48) 116 (fun m (x y : Word → ℕ) =>
      (∀ i, y i = x i ∧ y i ≤ m) ∧ Reads l (x 0) (x 1) c) := by
  let sel : Fin 4 → A → Prop := fun k a => k = 0 ∨ ∃ i : Fin 3, k = i.succ ∧ a = (c i).1
  have sel₀ (v) : digits v (keep (sel 0) l) = digits v l := by
    rw [keep_all fun a _ => Or.inl rfl]
  have sel₁ (v) (i : Fin 3) : digits v (keep (sel i.succ) l) = v (c i).1 := by
    rw [← digits_single v hl (hc i)]
    rw [keep_congr fun a _ => ?_]
    simp [sel,Fin.succ_ne_zero]
  let d : Disj (Scan ⊕ Word) := fun i => (.inl (.inr i.succ),(c i).2)
  obtain ⟨T,s,hs,h⟩ := build_disj d
  have h₁ := Built.all (univ : Finset Word) (fun _ => 2)
    (p:=fun i m (x : Scan ⊕ Word → ℕ) => x (.inr i) = x (.inl (.inl i)) ∧ x (.inr i) ≤ m)
    fun i _ => build_equal _ _
  have h₂ := build_equal (A:=Scan ⊕ Word) (.inl (.inr 0)) (.inr 1)
  have h₄ := (Built.hide (build_tests s (.inl (.inl (.inl 0)) : (Scan ⊕ Word) ⊕ T))).relax
    (show 4 * s.length + 2 ≤ 30 by omega)
  have h₅ := ((h₁.both h₂).both h₄).step.relax (n':=36) (k':=116) (by simp) (by simp)
  refine (((read_step sel l hl).comp h₅).relax (by omega) le_rfl).congr fun m x y => ?_
  simp only [mem_univ,forall_const,Sum.elim_inl,Sum.elim_inr,exists_and_right,← h]
  constructor
  · rintro ⟨u,⟨hu,v,hv,hk⟩,⟨h₁,h₂,-⟩,h₃,-⟩
    refine ⟨fun i => ⟨(h₁ i).1.trans (hu i).1,(h₁ i).2⟩,v,hv,?_,?_⟩
    · rw [← sel₀ v,← (hk 0).1,← h₂,(h₁ 1).1,(hu 1).1]
    obtain ⟨p,hp,hs⟩ := h₃
    simp only [Sum.elim_inl,d,(hk _).1,sel₁,(hu 0).1] at hp hs
    exact ⟨p,hp,hs⟩
  rintro ⟨h₁,v,hv,hw,p,hp,hs⟩
  refine ⟨Sum.elim x fun k => digits v (keep (sel k) l),⟨fun i => ⟨rfl,?_⟩,v,hv,
    fun k => ⟨rfl,?_⟩⟩,⟨h₁,?_,(h₁ 1).2⟩,⟨p,?_,?_⟩,?_⟩
  · exact (h₁ i).1.ge.trans (h₁ i).2
  · exact (digits_filter_le v (sel k) l).trans (hw.ge.trans ((h₁ 1).1.ge.trans (h₁ 1).2))
  · rw [Sum.elim_inr,sel₀,(h₁ 1).1,hw]
  · simpa only [Sum.elim_inl,Sum.elim_inr,d,sel₁] using hp
  · simpa only [Sum.elim_inl,Sum.elim_inr] using hs
  exact (h₁ 0).1.ge.trans (h₁ 0).2

theorem formula_step (l : List A) (hl : l.Nodup) (f : Formula A)
    (hf : ∀ c ∈ f, ∀ i, (c i).1 ∈ l) :
    Step (f.length * (22 * l.length + 48) + 4) 116 (fun m (x y : Word → ℕ) =>
      (∀ i, y i = x i ∧ y i ≤ m) ∧ ∀ c ∈ f, Reads l (x 0) (x 1) c) := by
  induction f with
  | nil =>
    have h₁ := Built.all (univ : Finset Word) (fun _ => 2)
      (p:=fun i m (x : Word ⊕ Word → ℕ) => x (.inr i) = x (.inl i) ∧ x (.inr i) ≤ m)
      fun i _ => build_equal _ _
    refine (h₁.step.relax (by simp) (by simp)).congr fun m x y => ?_
    simp
  | cons c f ih =>
    rw [List.forall_mem_cons] at hf
    refine (((clause_step l hl c hf.1).comp (ih hf.2)).relax
      (by rw [List.length_cons,add_mul]; omega) le_rfl).congr fun m x y => ?_
    rw [List.forall_mem_cons]
    constructor
    · rintro ⟨u,⟨h₁,h₂⟩,h₃,h₄⟩
      obtain rfl : u = x := funext fun i => (h₁ i).1
      exact ⟨h₃,h₂,h₄⟩
    rintro ⟨h₁,h₂,h₃⟩
    exact ⟨x,⟨fun i => ⟨rfl,(h₁ i).1.ge.trans (h₁ i).2⟩,h₂⟩,h₁,h₃⟩

/-- Rows after the last clause. -/
def lastRows (h B R : ℕ) := 22 * h + 14 * B.log2 + 14 * R.log2 + 53

/-- The last read gives the input part of the length. -/
theorem last_step (l t : List A) (hl : l.Nodup) (B : ℕ) {R : ℕ} (hR : 0 < R) :
    Step (lastRows l.length B R) 116 (fun m (x : Word → ℕ) (_ : Empty → ℕ) =>
      (∀ i, x i ≤ m) ∧ ∃ v : A → ℕ, (∀ a ∈ l, v a ≤ x 0) ∧ x 1 = digits v l ∧
        ∃ w, (w = 0 ∨ R ≤ w) ∧ m = B * x 0 + digits v (keep (· ∈ t) l) + w) := by
  let sel : Fin 4 → A → Prop := fun k a => k = 0 ∨ a ∈ t
  have sel₀ (v) : digits v (keep (sel 0) l) = digits v l := by
    rw [keep_all fun a _ => Or.inl rfl]
  have sel₁ (v) : digits v (keep (sel 1) l) = digits v (keep (· ∈ t) l) := by
    rw [keep_congr fun a _ => ?_]
    simp [sel]
  have h₁ : Step 6 116 (fun m (x : Scan → ℕ) (y : Fin 5 → ℕ) => ((y 0 = x (.inl 0) ∧ y 0 ≤ m) ∧
      y 1 = x (.inr 1) ∧ y 1 ≤ m) ∧ x (.inl 1) = x (.inr 0) ∧ x (.inl 1) ≤ m) :=
    (((build_equal (.inl (.inl 0)) (.inr 0)).both (build_equal (.inl (.inr 1)) (.inr 1))).both
      (build_equal (.inl (.inr 0)) (.inl (.inl 1)))).step (A:=Scan) (B:=Fin 5) |>.relax
        (by simp) (by simp)
  have h₂ := (mul_step (A:=Fin 5) (i:=0) (o:=2) (by decide) B).relax (k':=116) le_rfl (by decide)
  have h₃ := (mul_step (A:=Fin 5) (i:=3) (o:=4) (by decide) R).relax (k':=116) le_rfl (by decide)
  have h₄ : Step 7 116 (fun m (x : Fin 5 → ℕ) (_ : Empty → ℕ) =>
      ∃ s ≤ x 4, x 2 + x 1 + (s + x 4) = m) := by
    let u : Fin 3 → (Fin 5 ⊕ Empty) ⊕ Fin 3 := .inr
    have h := (((build_le (u 0) (.inl (.inl 4))).both
      (build_sum (.inl (.inl 2)) (.inl (.inl 1)) (u 1))).both
      (build_sum (u 0) (.inl (.inl 4)) (u 2))).both (Built.atom (.two (u 1) (u 2)))
    refine ((Built.hide h).step.relax (by simp) (by simp)).congr fun m x y => ?_
    simp only [u,Sum.elim_inl,Sum.elim_inr,Clause.run]
    constructor
    · rintro ⟨z,⟨⟨⟨h₁,-⟩,h₂,-⟩,h₃,-⟩,h₄⟩
      exact ⟨z 0,h₁,by omega⟩
    rintro ⟨s,hs,hm⟩
    refine ⟨![s,x 2 + x 1,s + x 4],⟨⟨⟨hs,?_⟩,rfl,?_⟩,rfl,?_⟩,hm⟩
    · omega
    · change x 2 + x 1 ≤ m; omega
    change s + x 4 ≤ m; omega
  rw [Fintype.card_fin,show bitRows 5 = 14 from rfl] at h₂ h₃
  refine (((((read_step sel l hl).comp h₁).comp h₂).comp h₃).comp h₄).relax
    (by unfold lastRows; omega) le_rfl |>.congr fun m x _ => ?_
  constructor
  · rintro ⟨a,⟨b,⟨c,⟨u,⟨hu,v,hv,hk⟩,⟨⟨h₁,-⟩,h₂,-⟩,h₃,h₃'⟩,h₄,h₅,-⟩,h₆,h₇,-⟩,s,hs,hm⟩
    rw [(hu 1).1] at h₃ h₃'
    refine ⟨Fin.forall_fin_two.mpr ⟨(hu 0).1 ▸ (hu 0).2,h₃'⟩,v,hv,?_,s + a 4,
      tail_decomp hR |>.mpr ⟨b 3,a 4,s,h₇,hs,rfl⟩,?_⟩
    · rw [h₃,(hk 0).1,sel₀]
    rw [← hm,(h₆ 2 (by decide)).1,(h₆ 1 (by decide)).1,(h₄ 1 (by decide)).1,h₅,h₁,h₂,(hu 0).1,
      (hk 1).1,sel₁]
  rintro ⟨hx,v,hv,hw,w,hw',hm⟩
  obtain ⟨q,u,r,hu,hr,rfl⟩ := (tail_decomp hR).mp hw'
  have hq : q ≤ u := hu ▸ Nat.le_mul_of_pos_left q hR
  generalize hi : digits v (keep (· ∈ t) l) = i at hm
  generalize hp : B * x 0 = p at hm
  refine ⟨![x 0,i,p,q,u],⟨![x 0,i,p,q,0],⟨![x 0,i,0,q,0],
    ⟨Sum.elim x fun k => digits v (keep (sel k) l),⟨fun i => ⟨rfl,hx i⟩,v,hv,
      fun k => ⟨rfl,?_⟩⟩,⟨⟨rfl,hx 0⟩,?_,?_⟩,?_,hx 1⟩,?_,?_,?_⟩,?_,?_,?_⟩,r,hr,?_⟩
  · exact (digits_filter_le v (sel k) l).trans (hw.ge.trans (hx 1))
  · rw [Sum.elim_inr,sel₁,hi]; rfl
  · change i ≤ m; omega
  · rw [Sum.elim_inr,sel₀,Sum.elim_inl,hw]
  · intro a ha
    have := hx 0
    fin_cases a <;> simp at ha ⊢ <;> omega
  · exact hp.symm
  · change p ≤ m; omega
  · intro a ha
    have := hx 0
    fin_cases a <;> simp at ha ⊢ <;> omega
  · exact hu
  · change u ≤ m; omega
  change p + i + (r + u) = m
  omega

/-! ### The spectrum -/

/-- Lengths described by scaled reads. -/
def Rereads (f : Formula A) (l t : List A) (B R m : ℕ) : Prop :=
  ∃ z w, (∀ c ∈ f, Reads l z w c) ∧ ∃ v : A → ℕ, (∀ a ∈ l, v a ≤ z) ∧ w = digits v l ∧
    ∃ e, (e = 0 ∨ R ≤ e) ∧ m = B * z + digits v (keep (· ∈ t) l) + e

theorem digits_exact {x y : A → ℕ} {l : List A} (hx : ∀ a ∈ l, x a ≤ 1) (hy : ∀ a ∈ l, y a ≤ 1)
    (h : digits x l = digits y l) : ∀ a ∈ l, x a = y a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.forall_mem_cons] at hx hy ⊢
    simp only [digits] at h
    have := hx.1
    have := hy.1
    exact ⟨by omega,ih hx.2 hy.2 (by omega)⟩

theorem digits_scale {x : A → ℕ} {l : List A} {z : ℕ} (hz : 0 < z) (hx : ∀ a ∈ l, x a ≤ z) :
    digits x l < z * 2 ^ l.length := by
  suffices digits x l + z ≤ z * 2 ^ l.length by omega
  induction l with
  | nil => simp [digits]
  | cons a l ih =>
    rw [List.forall_mem_cons] at hx
    have := ih hx.2
    have := hx.1
    rw [digits,List.length_cons,pow_succ,← mul_assoc]
    omega

theorem zero_scores (c : Disj A) : Scores c 0 fun _ => 0 :=
  ⟨fun _ => 0,fun i => by cases h : (c i).2 <;> simp [Ballot],rfl⟩

theorem Scores.congr {c : Disj A} {z : ℕ} {x y : A → ℕ} (h : Scores c z x)
    (e : ∀ i, x (c i).1 = y (c i).1) : Scores c z y := by
  obtain ⟨p,hp,hs⟩ := h
  exact ⟨p,fun i => e i ▸ hp i,hs⟩

theorem rereads_iff (f : Formula A) (l t : List A) (hf : ∀ c ∈ f, ∀ i, (c i).1 ∈ l)
    {B R m : ℕ} (hR : R ≤ 2 * B) :
    Rereads f l t B R m ↔ SatWindow f (keep (· ∈ t) l) B R m := by
  constructor
  · rintro ⟨z,w,hc,v,hv,hw,e,he,hm⟩
    by_cases h : R ≤ m
    · exact Or.inr (Or.inl h)
    have he0 : e = 0 := by omega
    have hz : z < 2 := by
      by_contra! hu
      have := Nat.mul_le_mul_left B hu
      omega
    interval_cases z
    · left
      rw [digits_zero fun a ha => hv a (mem_keep.mp ha).1] at hm
      omega
    have hs : Checks f 1 v := by
      intro c hcf
      obtain ⟨v',hv',hw',hs⟩ := hc c hcf
      exact hs.congr fun i => digits_exact hv' hv (hw'.symm.trans hw) _ (hf c hcf i)
    refine Or.inr (Or.inr ⟨_,hs.sound,?_⟩)
    rw [hm,he0,mul_one,add_zero]
    refine congrArg _ (digits_eq fun a ha => ?_)
    have := hv a (mem_keep.mp ha).1
    by_cases h₁ : v a = 1
    · simp [h₁]
    simp [h₁]; omega
  rintro (rfl | hr | ⟨y,hy,hm⟩)
  · exact ⟨0,0,fun c _ => ⟨fun _ => 0,fun _ _ => le_rfl,(digits_zero (by simp)).symm,zero_scores c⟩,
      fun _ => 0,fun _ _ => le_rfl,(digits_zero (by simp)).symm,0,Or.inl rfl,
      by rw [digits_zero (by simp)]; simp⟩
  · exact ⟨0,0,fun c _ => ⟨fun _ => 0,fun _ _ => le_rfl,(digits_zero (by simp)).symm,zero_scores c⟩,
      fun _ => 0,fun _ _ => le_rfl,(digits_zero (by simp)).symm,m,Or.inr hr,
      by rw [digits_zero (by simp)]; simp⟩
  have h₁ : ∀ a ∈ l, (y a).toNat ≤ 1 := fun a _ => Bool.toNat_le _
  exact ⟨1,_,fun c hc => ⟨_,h₁,rfl,hy.checks c hc⟩,_,h₁,rfl,0,Or.inl rfl,by rw [hm]; simp⟩

/-- Order of the network for `c` clauses on `h` variables. -/
def narrowCost (c h B R : ℕ) := 66 * (c * (22 * h + 48) + lastRows h B R + 5) + 6

/-- Proposition 7 at bounded pathwidth, for a list `l` of all relevant variables. The
prescribed lengths start at any `B` that is at least `2 ^ l.length`. -/
theorem narrow_shift (f : Formula A) (l t : List A) (hl : l.Nodup)
    (hf : ∀ c ∈ f, ∀ i, (c i).1 ∈ l) {B R : ℕ} (hB : 2 ^ l.length ≤ B) (hR : 0 < R)
    (hBR : R ≤ 2 * B) :
    Realizes (SatWindow f (keep (· ∈ t) l) B R) (narrowCost f.length l.length B R)
      535 := by
  have h := ((formula_step l hl f hf).comp (last_step l t hl B hR)).graph
  refine (h.mono (by unfold narrowCost; omega) (by decide)).iff fun m => ?_
  rw [← rereads_iff f l t hf hBR]
  constructor
  · rintro ⟨x,-,u,⟨hu,hc⟩,hb,v,hv,hw,e,he,hm⟩
    obtain rfl : u = x := funext fun i => (hu i).1
    exact ⟨_,_,hc,v,hv,hw,e,he,hm⟩
  rintro ⟨z,w,hc,v,hv,hw,e,he,hm⟩
  have hB₀ : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hzm : z ≤ m := by
    have := Nat.le_mul_of_pos_left z hB₀
    omega
  have hwm : w ≤ m := by
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · rw [hw,digits_zero hv]; exact Nat.zero_le _
    have h₁ : digits v l < z * 2 ^ l.length := digits_scale hz hv
    have h₂ := Nat.mul_le_mul_left z hB
    rw [mul_comm z B] at h₂
    omega
  refine ⟨![z,w],Empty.elim,![z,w],⟨fun i => ⟨rfl,?_⟩,hc⟩,?_,v,hv,hw,e,he,hm⟩
  · fin_cases i
    · exact hzm
    exact hwm
  exact Fin.forall_fin_two.mpr ⟨hzm,hwm⟩

end
end FullCuts
