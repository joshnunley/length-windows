import Flow.Build

/-! Small addition and doubling systems. All intermediate values remain on the same grid. -/

namespace FullCuts
open Finset Function
noncomputable section

open Clause

variable {A : Type} {n : ℕ}

theorem build_sum (a b c : A) : Built 2 (fun m x => x c = x a + x b ∧ x c ≤ m) := by
  let v : A ⊕ Unit := .inr ()
  have h := (Built.atom (three (.inl a) (.inl b) v)).both (Built.atom (two (.inl c) v))
  apply (Built.hide h).congr
  intro m x
  simp only [run,v,Sum.elim_inl,Sum.elim_inr]
  exact ⟨by rintro ⟨y,h₁,h₂⟩; omega,fun h => ⟨fun _ => m-x c,by dsimp only; omega⟩⟩

theorem build_zero (a : A) : Built 2 (fun _ x => x a = 0) := by
  apply (build_sum a a a).congr
  intro m x; omega

theorem build_full (a : A) : Built 2 (fun m x => x a = m) := by
  let v : A ⊕ Unit := .inr ()
  have h := (Built.atom (three v v (.inl a))).both (Built.atom (two v (.inl a)))
  apply (Built.hide h).congr
  intro m x
  simp only [run,v,Sum.elim_inl,Sum.elim_inr]
  exact ⟨by rintro ⟨y,h₁,h₂⟩; omega,fun h => ⟨fun _ => 0,by dsimp only; omega⟩⟩

theorem build_equal (a b : A) : Built 2 (fun m x => x b = x a ∧ x b ≤ m) := by
  let v : A ⊕ Unit := .inr ()
  have h := (Built.atom (two (.inl a) v)).both (Built.atom (two (.inl b) v))
  apply (Built.hide h).congr
  intro m x
  simp only [run,v,Sum.elim_inl,Sum.elim_inr]
  exact ⟨by rintro ⟨y,h₁,h₂⟩; omega,fun h => ⟨fun _ => m-x b,by dsimp only; omega⟩⟩

theorem build_bit (a b c : A) (u : ℕ) (hu : u < 2) :
    Built 4 (fun m x => x c = 2 * x b + u * x a ∧ x c ≤ m) := by
  let v : A ⊕ Unit := .inr ()
  interval_cases u
  · apply ((build_sum b b c).relax (by decide : 2 ≤ 4)).congr
    intro m x; simp [two_mul]
  have h := (build_sum (.inl b) (.inl b) v).both (build_sum v (.inl a) (.inl c))
  apply (Built.hide h).congr
  intro m x
  simp only [v,Sum.elim_inl,Sum.elim_inr,one_mul]
  exact ⟨by rintro ⟨y,⟨h₁,h₂⟩,h₃,h₄⟩; omega,fun h => ⟨fun _ => 2*x b,by dsimp only; omega⟩⟩

def cost (q : ℕ) := 4 * q.log2 + 2

theorem build_mul (q : ℕ) (a b : A) :
    Built (cost q) (fun m x => x b = q * x a ∧ x b ≤ m) := by
  induction q using Nat.strong_induction_on generalizing A with
  | h q ih =>
    by_cases hq : q < 2
    · interval_cases q
      · apply (build_zero b).congr; intro m x; simp; omega
      apply (build_equal a b).congr; intro m x; simp
    have h₂ := le_of_not_gt hq
    let v : A ⊕ Unit := .inr ()
    have g := (ih (q/2) (by omega) (.inl a) v).both
      (build_bit (.inl a) v (.inl b) (q%2) (Nat.mod_lt _ (by decide)))
    have he : cost (q/2) + 4 = cost q := by
      unfold cost
      rw [Nat.log2_def q,ite_eq_left h₂]; omega
    rw [← he]
    apply (Built.hide g).congr
    intro m x
    simp only [v,Sum.elim_inl,Sum.elim_inr]
    have hl : q * x a = 2 * (q / 2 * x a) + q%2 * x a := by
      rw [← mul_assoc,← add_mul];congr 1;omega
    rw [hl]
    exact ⟨by rintro ⟨y,⟨h₁,h₂'⟩,h₃,h₄⟩; omega,fun h => ⟨fun _ => q/2*x a,by dsimp only; omega⟩⟩


theorem build_dot {I : Type} (g : I → ℕ) (s : Finset I) (v : I → A) (b : A) :
    Built (2+∑ i ∈ s, (cost (g i)+2)) (fun m x =>
      x b = ∑ i ∈ s, x (v i) * g i ∧ x b ≤ m) := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
    simp only [sum_empty,add_zero]
    apply (build_zero b).congr
    intro m x;omega
  | @insert a s ha ih =>
    let c : A ⊕ Bool := .inr false
    let d : A ⊕ Bool := .inr true
    have h := ((ih (Sum.inl ∘ v) c).both (build_mul (g a) (.inl (v a)) d)).both
      (build_sum d c (.inl b))
    rw [sum_insert ha]
    refine ((Built.hide h).relax (by omega)).congr ?_
    intro m x
    simp only [comp_apply,c,d,Sum.elim_inl,Sum.elim_inr,sum_insert ha,mul_comm (g a)]
    constructor
    · rintro ⟨y,⟨⟨h₁,h₂⟩,h₃,h₄⟩,h₅,h₆⟩
      omega
    intro h₁
    refine ⟨fun z => if z then x (v a)*g a else ∑ i ∈ s, x (v i)*g i,?_⟩
    simp only [ite_true,Bool.false_eq_true,ite_false,true_and]
    omega

end
end FullCuts
