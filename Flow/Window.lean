import Flow.Spectrum

/-! Programming the first interval of a cofinite spectrum. -/

namespace FullCuts
open Finset Function
noncomputable section

variable {A B : Type} {a b c : A}

theorem build_le (a b : A) :
    Built 2 (fun m x => x a ≤ x b ∧ x b ≤ m) := by
  let u : A ⊕ Unit := .inr ()
  apply (Built.hide (build_sum (.inl a) u (.inl b))).congr
  intro m x
  simp only [u,Sum.elim_inl,Sum.elim_inr]
  exact ⟨by rintro ⟨y,h⟩; omega,fun h => ⟨fun _ => x b-x a,by dsimp; omega⟩⟩

theorem build_test (c : Clause A) (z : A) :
    Built 4 (fun m x => c.run x = x z ∧ x z ≤ m) := by
  cases c with
  | two a b =>
    apply ((build_sum a b z).relax (by decide : 2 ≤ 4)).congr
    intro m x; simp [Clause.run,eq_comm]
  | three a b d =>
    let v : A ⊕ Unit := .inr ()
    have h := (build_sum (.inl a) (.inl b) v).both (build_sum v (.inl d) (.inl z))
    apply (Built.hide h).congr
    intro m x
    simp only [v,Sum.elim_inl,Sum.elim_inr,Clause.run]
    exact ⟨by rintro ⟨y,hy⟩; omega,fun h => ⟨fun _ => x a+x b,by dsimp; omega⟩⟩

theorem build_tests (s : System A) (z : A) :
    Built (4*s.length+2) (fun m x => Valid s (x z) x ∧ x z ≤ m) := by
  induction s with
  | nil =>
    simp only [List.length_nil,mul_zero,zero_add]
    apply (build_equal z z).congr
    intro m x; simp [Valid]
  | cons c s ih =>
    refine (((build_test c z).both ih).relax (by simp; omega)).congr ?_
    intro m x
    simp only [Valid,List.mem_cons,or_imp,forall_and,forall_eq]
    tauto

/-- Read the named variables in little-endian order. -/
def digits (x : A → ℕ) : List A → ℕ
  | [] => 0
  | a :: t => 2 * digits x t + x a

@[simp] theorem digits_map (f : A → B) (x : B → ℕ) (t : List A) :
    digits x (t.map f) = digits (x ∘ f) t := by
  induction t <;> simp_all [digits]

theorem build_digits (t : List A) (z b : A) :
    Built (6*t.length+4) (fun m x => (∀ a ∈ t, x a ≤ x z) ∧
      x z ≤ m ∧ x b = digits x t ∧ x b ≤ m) := by
  suffices ∀ {B : Type} (f : A → B) (z b : B),
      Built (6*t.length+4) (fun m x => (∀ a ∈ t, x (f a) ≤ x z) ∧
      x z ≤ m ∧ x b = digits (x ∘ f) t ∧ x b ≤ m) from this id z b
  induction t with
  | nil =>
    intro B f z b
    have h := (build_equal z z).both (build_zero b)
    apply h.congr
    intro m x
    simp [digits];omega
  | cons a t ih =>
    intro B f z b
    let v : B ⊕ Unit := .inr ()
    have h := ((ih (Sum.inl ∘ f) (.inl z) v).both
      (build_bit (.inl (f a)) v (.inl b) 1 (by decide))).both (build_le (.inl (f a)) (.inl z))
    refine ((Built.hide h).relax (by simp; omega)).congr ?_
    intro m x
    simp only [v,Sum.elim_inl,Sum.elim_inr,comp_apply,digits,
      List.forall_mem_cons,one_mul,show ∀ y : Unit → ℕ, Sum.elim x y ∘ (Sum.inl ∘ f) = x ∘ f from fun _ => rfl]
    constructor
    · rintro ⟨y,⟨⟨h₁,h₂,h₃,h₄⟩,h₅,h₆⟩,h₇,h₈⟩
      exact ⟨⟨h₇,h₁⟩,h₂,h₅.trans (congrArg (fun u => 2 * u + x (f a)) h₃),h₆⟩
    rintro ⟨⟨ha,ht⟩,hz,hb,hm⟩
    exact ⟨fun _ => digits (x ∘ f) t,⟨⟨ht,hz,rfl,by dsimp; omega⟩,hb,hm⟩,ha,hz⟩

theorem tail_decomp {R a : ℕ} (hR : 0 < R) :
    (a = 0 ∨ R ≤ a) ↔ ∃ t u r : ℕ, u = R*t ∧ r ≤ u ∧ a = r+u := by
  constructor
  · rintro (rfl|h)
    · exact ⟨0,0,0,by simp⟩
    have ht := Nat.div_pos h hR
    have hu : R ≤ R * (a/R) := Nat.le_mul_of_pos_right R ht
    exact ⟨a/R,R*(a/R),a%R,rfl,(Nat.mod_lt _ hR).le.trans hu,(Nat.mod_add_div a R).symm⟩
  rintro ⟨t,u,r,rfl,hr,ha⟩
  by_cases ht : t = 0
  · subst t; simp at *; omega
  have hu := Nat.le_mul_of_pos_right R (Nat.pos_of_ne_zero ht)
  omega

theorem build_tail (R : ℕ) (hR : 0 < R) (a : A) :
    Built (cost R+4) (fun m x => (x a = 0 ∨ R ≤ x a) ∧ x a ≤ m) := by
  let t : A ⊕ Fin 3 := .inr 0
  let u : A ⊕ Fin 3 := .inr 1
  let r : A ⊕ Fin 3 := .inr 2
  have h := ((build_mul R t u).both (build_le r u)).both (build_sum r u (.inl a))
  apply (Built.hide h).congr
  intro m x
  rw [tail_decomp hR]
  simp only [t,u,r,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨y,⟨⟨hu,_⟩,hr,_⟩,ha,hm⟩
    exact ⟨⟨_,_,_,hu,hr,ha⟩,hm⟩
  rintro ⟨⟨t,u,r,hu,hr,ha⟩,hm⟩
  have hh : u ≤ m := by omega
  exact ⟨![t,u,r],⟨⟨hu,hh⟩,hr,hh⟩,ha,hm⟩

def Window (s : System A) (t : List A) (N R m : ℕ) : Prop :=
  m = 0 ∨ R ≤ m ∨
  ∃ x, Valid s 1 x ∧ (∀ a ∈ t, x a ≤ 1) ∧ m = N + digits x t

theorem digits_zero {t : List A} {x : A → ℕ} (h : ∀ a ∈ t, x a ≤ 0) :
    digits x t = 0 := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [List.forall_mem_cons] at h
    simp [digits,ih h.2,Nat.eq_zero_of_le_zero h.1]

theorem zero_valid (s : System A) : Valid s 0 (fun _ => 0) := by
  intro c _; cases c <;> rfl

def WindowData (s : System A) (t : List A) (N R m : ℕ) : Prop :=
  ∃ z x, Valid s z x ∧ (∀ a ∈ t, x a ≤ z) ∧
    ∃ w, (w = 0 ∨ R ≤ w) ∧ m = N*z + digits x t + w

theorem window_iff (s : System A) (t : List A) (N R m : ℕ) (hR : R ≤ 2*N) :
    WindowData s t N R m ↔ Window s t N R m := by
  constructor
  · rintro ⟨z,x,hx,hb,w,hw,hm⟩
    by_cases h : R ≤ m
    · exact Or.inr (Or.inl h)
    have hw0 : w = 0 := by omega
    have hz : z < 2 := by
      by_contra! hu
      have he := Nat.mul_le_mul_left N hu
      omega
    interval_cases z
    · left
      rw [digits_zero hb] at hm;omega
    · exact Or.inr (Or.inr ⟨x,hx,hb,by omega⟩)
  rintro (rfl|hr|⟨x,hx,hb,hm⟩)
  · exact ⟨0,_,zero_valid s,fun _ _ => le_rfl,0,Or.inl rfl,
      by rw [digits_zero (by simp)];simp⟩
  · exact ⟨0,_,zero_valid s,fun _ _ => le_rfl,m,Or.inr hr,
      by rw [digits_zero (by simp)];simp⟩
  exact ⟨1,_,hx,hb,0,Or.inl rfl,by omega⟩

def windowCost (s : System A) (t : List A) (N R : ℕ) :=
  4*s.length + 6*t.length + cost N + cost R + 16

theorem build_total (N R : ℕ) (hr : 0 < R) (z b : A) :
    Built (cost N + cost R + 10) (fun m x =>
      ∃ w, (w = 0 ∨ R ≤ w) ∧ m = N*x z + x b + w) := by
  let u : A ⊕ Fin 4 := .inr 0
  let d : A ⊕ Fin 4 := .inr 1
  let w : A ⊕ Fin 4 := .inr 2
  let y : A ⊕ Fin 4 := .inr 3
  have h := ((((build_mul N (.inl z) u).both (build_sum u (.inl b) d)).both
    (build_tail R hr w)).both (build_sum d w y)).both (build_full y)
  refine ((Built.hide h).relax (by omega)).congr ?_
  intro m x
  simp only [u,d,w,y,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨p,⟨⟨⟨⟨hu,_⟩,hd,_⟩,hw,_⟩,hy,_⟩,hm⟩
    exact ⟨_,hw,by omega⟩
  rintro ⟨r,hr',hm⟩
  have hu : N*x z ≤ m := by omega
  have hd : N*x z+x b ≤ m := by omega
  have hw : r ≤ m := by omega
  exact ⟨![N*x z,N*x z+x b,r,m],⟨⟨⟨⟨rfl,hu⟩,rfl,hd⟩,hr',hw⟩,hm,le_rfl⟩,rfl⟩

/-- Prescribe a projected exact-one formula on the interval from N through
R-1. All lengths from R on work. The number of vertices is linear in the
formula length, the number of bits read and the bit lengths of N and R. -/
theorem window (s : System A) (t : List A) {N R : ℕ} (hn : 0 < N)
    (hr : 0 < R) (hR : R ≤ 2*N) :
    Represents (Window s t N R) (66 * (windowCost s t N R + 1) + 6) := by
  let z : A ⊕ Bool := .inr false
  let b : A ⊕ Bool := .inr true
  have h := ((build_tests (s.map (Clause.map Sum.inl)) z).both
    (build_digits (t.map Sum.inl) z b)).both (build_total N R hr z b)
  have hc : 4*(s.map (Clause.map (Sum.inl : A → A ⊕ Bool))).length + 2 +
      (6*(t.map (Sum.inl : A → A ⊕ Bool)).length + 4) +
      (cost N + cost R + 10) ≤ windowCost s t N R := by
    simp only [List.length_map,windowCost]; omega
  apply ((Built.hide h).relax hc).graph.iff
  intro m
  rw [← window_iff s t N R m hR]
  simp only [z,b,Sum.elim_inr,valid_map,List.forall_mem_map,Sum.elim_inl,digits_map,
    show ∀ (x : A → ℕ) (p : Bool → ℕ), Sum.elim x p ∘ Sum.inl = x from fun _ _ => rfl]
  constructor
  · rintro ⟨x,p,⟨⟨hs,_⟩,ht,_,he,_⟩,w,hw,hm⟩
    exact ⟨_,_,hs,ht,w,hw,by omega⟩
  rintro ⟨a,x,hs,ht,w,hw,hm⟩
  have ha : a ≤ m := by have := Nat.le_mul_of_pos_left a hn;omega
  exact ⟨x,fun c => if c then digits x t else a,⟨⟨hs,ha⟩,ht,ha,rfl,
    show digits x t ≤ m by omega⟩,w,hw,hm⟩

#print axioms window

end
end FullCuts
