import Flow.Steps

/-! Register programs of bounded width: multiplication by a constant and running sums. -/

namespace FullCuts
open Finset Function
noncomputable section
open scoped Classical

variable {A B : Type}

theorem Built.none : Built 0 (fun _ (_ : A → ℕ) => True) :=
  ⟨Unit,[],le_rfl,fun m x => by simp [Valid]⟩

theorem Built.all {I : Type} (s : Finset I) (c : I → ℕ) {p : I → ℕ → (A → ℕ) → Prop}
    (h : ∀ i ∈ s, Built (c i) (p i)) :
    Built (∑ i ∈ s, c i) (fun m x => ∀ i ∈ s, p i m x) := by
  induction s using Finset.induction_on with
  | empty => exact Built.none.congr fun m x => by simp
  | @insert a s ha ih =>
    rw [sum_insert ha]
    refine ((h a (mem_insert_self _ _)).both
      (ih fun i hi => h i (mem_insert_of_mem hi))).congr fun m x => ?_
    simp

/-- Copy every register except `o`. -/
theorem build_keep [Fintype A] (o : A) :
    Built (2 * Fintype.card A) (fun m (x : A ⊕ A → ℕ) =>
      ∀ a, a ≠ o → x (.inr a) = x (.inl a) ∧ x (.inr a) ≤ m) := by
  have h := Built.all (univ.erase o) (fun _ => 2) (p:=fun a m (x : A ⊕ A → ℕ) =>
    x (.inr a) = x (.inl a) ∧ x (.inr a) ≤ m) fun a _ => build_equal _ _
  refine (h.relax ?_).congr fun m x => by simp
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 2 (card_le_univ _)

/-- Rows for one bit of a multiplication on the registers `A`. -/
def bitRows (n : ℕ) := 2 * n + 4

/-- The number of live names during a multiplication on the registers `A`. -/
def bitWidth (n : ℕ) := 2 * n + 3 * bitRows n

/-- Put `q` times register `i` into register `o`, keeping the other registers. The number of
rows is linear in the bit length of `q` and the width does not depend on `q`. -/
theorem mul_step [Fintype A] {i o : A} (hio : i ≠ o) (q : ℕ) :
    Step ((q.log2 + 1) * bitRows (Fintype.card A)) (bitWidth (Fintype.card A))
      (fun m (x y : A → ℕ) => (∀ a, a ≠ o → y a = x a ∧ y a ≤ m) ∧ y o = q * x i ∧ y o ≤ m) := by
  have base (p : ℕ → (A ⊕ A → ℕ) → Prop) (hp : Built 4 p) :
      Step (bitRows (Fintype.card A)) (bitWidth (Fintype.card A))
        (fun m (x y : A → ℕ) => (∀ a, a ≠ o → y a = x a ∧ y a ≤ m) ∧ p m (Sum.elim x y)) := by
    have := ((build_keep o).both hp).step
    exact this.relax le_rfl (by unfold bitWidth bitRows; omega)
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq : q < 2
    · have hl : q.log2 = 0 := by interval_cases q <;> decide
      rw [hl,zero_add,one_mul]
      interval_cases q
      · refine (base _ ((build_zero (.inr o)).relax (by decide))).congr fun m x y => ?_
        simp only [Sum.elim_inr,zero_mul]
        refine and_congr_right fun _ => ?_
        omega
      refine (base _ ((build_equal (.inl i) (.inr o)).relax (by decide))).congr fun m x y => ?_
      simp only [Sum.elim_inr,Sum.elim_inl,one_mul]
    have h₂ := le_of_not_gt hq
    have he : q.log2 = (q/2).log2 + 1 := by rw [Nat.log2_def q,ite_eq_left h₂]
    have h := (ih (q/2) (by omega)).comp
      (base _ (build_bit (.inl i) (.inl o) (.inr o) (q%2) (Nat.mod_lt _ (by decide))))
    rw [he,add_mul _ 1,one_mul]
    refine h.congr fun m x y => ?_
    simp only [Sum.elim_inl,Sum.elim_inr]
    have hl : q * x i = 2 * (q / 2 * x i) + q%2 * x i := by
      rw [← mul_assoc,← add_mul];congr 1;omega
    rw [hl]
    constructor
    · rintro ⟨u,⟨h₁,h₂,h₃⟩,h₄,h₅,h₆⟩
      refine ⟨fun a ha => ⟨(h₄ a ha).1.trans (h₁ a ha).1,(h₄ a ha).2⟩,?_,h₆⟩
      rw [h₅,h₂,(h₁ i hio).1]
    rintro ⟨h₁,h₂,h₃⟩
    refine ⟨update y o (q/2 * x i),⟨fun a ha => ?_,?_,?_⟩,fun a ha => ?_,?_,h₃⟩
    · rw [update_of_ne ha]; exact h₁ a ha
    · rw [update_self]
    · rw [update_self]; omega
    · rw [update_of_ne ha]; exact ⟨rfl,(h₁ a ha).2⟩
    rw [update_self,update_of_ne hio,(h₁ i hio).1,h₂]

/-! ### Sums of multiples of listed generators -/

/-- Add some multiple of `g` to a running total. -/
theorem add_multiple (g : ℕ) :
    Step ((g.log2 + 1) * 10 + 4) 36
      (fun m (x y : Unit → ℕ) => (∃ a, y () = x () + a * g) ∧ x () ≤ m ∧ y () ≤ m) := by
  have h₁ : Step 2 36 (fun m (x : Unit → ℕ) (y : Fin 3 → ℕ) => y 2 = x () ∧ y 2 ≤ m) :=
    ((build_equal (.inl ()) (.inr 2)).step (A:=Unit) (B:=Fin 3)).relax le_rfl (by decide)
  have h₂ := mul_step (A:=Fin 3) (i:=0) (o:=1) (by decide) g
  have h₃ : Step 2 36 (fun m (x : Fin 3 → ℕ) (y : Unit → ℕ) => y () = x 2 + x 1 ∧ y () ≤ m) :=
    ((build_sum (.inl 2) (.inl 1) (.inr ())).step (A:=Fin 3) (B:=Unit)).relax le_rfl (by decide)
  rw [Fintype.card_fin,show bitWidth 3 = 36 from rfl,show bitRows 3 = 10 from rfl] at h₂
  refine (((h₁.comp h₂).comp h₃).relax (by omega) le_rfl).congr fun m x y => ?_
  constructor
  · rintro ⟨v,⟨u,⟨h₁,h₂⟩,h₃,h₄,h₅⟩,h₆,h₇⟩
    have h := h₃ 2 (by decide)
    refine ⟨⟨u 0,?_⟩,by omega,h₇⟩
    rw [h₆,h.1,h₁,h₄,mul_comm]
  rintro ⟨⟨a,ha⟩,hx,hy⟩
  by_cases hg : g = 0
  · subst hg
    refine ⟨![0,0,x ()],⟨![0,0,x ()],⟨rfl,hx⟩,?_,by simp,by simp⟩,by simpa using ha,hy⟩
    intro i hi
    fin_cases i <;> simp at hi ⊢
    exact hx
  have hag : a ≤ a * g := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hg)
  refine ⟨![a,g*a,x ()],⟨![a,0,x ()],⟨rfl,hx⟩,?_,by simp,?_⟩,?_,hy⟩
  · intro i hi
    fin_cases i <;> simp at hi ⊢ <;> omega
  · simp only [Matrix.cons_val_one,Matrix.cons_val_zero]
    rw [mul_comm]; omega
  · simp only [Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.cons_val]
    rw [mul_comm]; exact ha

def listRows (l : List ℕ) := (l.map fun g => (g.log2 + 1) * 10 + 4).sum

theorem add_list (l : List ℕ) :
    Step (listRows l + 2) 36 (fun m (x y : Unit → ℕ) =>
      (∃ t ∈ AddSubmonoid.closure {g | g ∈ l}, y () = x () + t) ∧ x () ≤ m ∧ y () ≤ m) := by
  induction l with
  | nil =>
    refine (((build_equal (.inl ()) (.inr ())).step (A:=Unit) (B:=Unit)).relax
      (by simp [listRows]) (by decide)).congr fun m x y => ?_
    simp only [Sum.elim_inl,Sum.elim_inr,List.not_mem_nil,Set.ofPred_false,
      AddSubmonoid.closure_empty,AddSubmonoid.mem_bot,exists_eq_left,add_zero]
    omega
  | cons g l ih =>
    refine (((add_multiple g).comp ih).relax (by simp [listRows]; omega) le_rfl).congr
      fun m x y => ?_
    have hc : {a | a ∈ g :: l} = {g} ∪ {a | a ∈ l} := by
      ext a; simp
    rw [hc,AddSubmonoid.closure_union]
    simp only [AddSubmonoid.mem_sup,AddSubmonoid.mem_closure_singleton,smul_eq_mul]
    constructor
    · rintro ⟨u,⟨⟨a,ha⟩,h₁,h₂⟩,⟨t,ht,h₃⟩,-,h₄⟩
      exact ⟨⟨a*g+t,⟨_,⟨a,rfl⟩,t,ht,rfl⟩,by omega⟩,h₁,h₄⟩
    rintro ⟨⟨_,⟨_,⟨a,rfl⟩,t,ht,rfl⟩,h⟩,h₁,h₂⟩
    exact ⟨fun _ => x () + a*g,⟨⟨a,rfl⟩,h₁,by dsimp only; omega⟩,⟨t,ht,by dsimp only; omega⟩,
      by dsimp only; omega,h₂⟩

/-- The first statement of Theorem 3 on listed generators: linear order in the total bit
length and pathwidth at most 215. -/
theorem list_graph (l : List ℕ) :
    Realizes (fun m => m ∈ AddSubmonoid.closure {g | g ∈ l}) (66 * (listRows l + 7) + 6) 215 := by
  have h₁ : Step 2 36 (fun m (x : Empty → ℕ) (y : Unit → ℕ) => y () = 0) :=
    ((build_zero (.inr ())).step (A:=Empty) (B:=Unit)).relax le_rfl (by decide)
  have h₃ : Step 2 36 (fun m (x : Unit → ℕ) (y : Empty → ℕ) => x () = m) :=
    ((build_full (.inl ())).step (A:=Unit) (B:=Empty)).relax le_rfl (by decide)
  refine (((h₁.comp (add_list l)).comp h₃).graph.mono (by omega) (by decide)).iff fun m => ?_
  constructor
  · rintro ⟨x,y,v,⟨u,h₁,⟨t,ht,h₂⟩,h₃,h₄⟩,h₅⟩
    rw [h₁,zero_add] at h₂
    rwa [← h₅,h₂]
  intro hm
  exact ⟨fun _ => 0,fun _ => 0,fun _ => m,⟨fun _ => 0,rfl,⟨m,hm,(zero_add m).symm⟩,
    Nat.zero_le _,le_rfl⟩,rfl⟩

end
end FullCuts
