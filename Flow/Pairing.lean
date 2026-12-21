import Mathlib

/-! Compressing a set of allowed block and residue pairs. -/
namespace FullCuts
open Finset

variable {I J : Type} [Fintype I] [Fintype J]

/-- Counts for two lists of the same length can be matched integrally. -/
theorem match_counts (a : I → ℕ) (c : J → ℕ) (h : ∑ i, a i = ∑ j, c j) :
    ∃ x : I → J → ℕ, (∀ i, ∑ j, x i j = a i) ∧ (∀ j, ∑ i, x i j = c j) := by
  classical
  let e : (Σ i, Fin (a i)) ≃ (Σ j, Fin (c j)) :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_sigma, Fintype.card_fin] using h)
  refine ⟨fun i j => ∑ k : Fin (a i), if (e ⟨i,k⟩).1 = j then 1 else 0, ?_, ?_⟩
  · intro i
    rw [sum_comm]
    simp
  intro j
  let f (b : Σ j, Fin (c j)) : ℕ := if b.1 = j then 1 else 0
  have he := e.sum_comp f
  rw [Fintype.sum_sigma, Fintype.sum_sigma] at he
  refine he.trans ?_
  rw [sum_eq_single j]
  · simp [f]
  · intro i _ hij
    simp [f,hij]
  · simp

theorem separate_weights (u : I → ℕ) (v : J → ℕ) (x : I → J → ℕ) :
    ∑ i, ∑ j, (u i + v j) * x i j =
      (∑ i, u i * ∑ j, x i j) + (∑ j, v j * ∑ i, x i j) := by
  simp only [add_mul, sum_add_distrib, mul_sum]
  exact congrArg (_ + ·) sum_comm

/-- P can index (chunk, pattern) pairs. Each class permits the entire Cartesian
product of its block set and its residue set, possibly empty. -/
theorem compress_patterns {P : Type} [Fintype P] {X Y : P → Type}
    [∀ p, Fintype (X p)] [∀ p, Fintype (Y p)]
    (u : ∀ p, X p → ℕ) (v : ∀ p, Y p → ℕ) (m : ℕ) :
    (∃ x : ∀ p, X p → Y p → ℕ, m = ∑ p, ∑ i, ∑ j, (u p i + v p j) * x p i j) ↔
    (∃ (a : ∀ p, X p → ℕ) (c : ∀ p, Y p → ℕ),
      (∀ p, ∑ i, a p i = ∑ j, c p j) ∧
      m = ∑ p, ((∑ i, u p i * a p i) + ∑ j, v p j * c p j)) := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨fun p i => ∑ j, x p i j, fun p j => ∑ i, x p i j, fun _ => sum_comm, h.trans ?_⟩
    exact sum_congr rfl fun p _ => separate_weights _ _ _
  rintro ⟨a,c,h,hm⟩
  choose x hx hy using fun p => match_counts (a p) (c p) (h p)
  refine ⟨x,hm.trans ?_⟩
  apply sum_congr rfl
  intro p _
  simp only [separate_weights, hx, hy]

#print axioms compress_patterns
end FullCuts
