import Flow.Prune

/-! The networks over which Theorem 3 minimizes: arbitrary simple graphs on three disjoint
pairs with a common positive demand, bounded nonterminal degree and bounded pathwidth. -/

namespace FullCuts
open Finset Function
noncomputable section
open scoped Classical

/-- A simple graph with exactly `n` vertices, six distinct terminals, a positive common
demand, nonterminal degrees at most six and pathwidth at most `w`, whose feasible lengths
under arbitrary fixed schedules are those satisfying `S`. -/
def Carries (S : ℕ → Prop) (n w : ℕ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (G : SimpleGraph X) (s t : Hue → X) (d : ℕ),
    Fintype.card X = n ∧ Injective (Sum.elim s t) ∧ 0 < d ∧
    (∀ v, (∀ i, v ≠ s i) → (∀ i, v ≠ t i) → G.degree v ≤ 6) ∧ PathwidthLE G w ∧
    ∀ m, Feasible (unitCap G) s t (fun _ => d) m ↔ S m

theorem Realizes.carries {S : ℕ → Prop} {n w : ℕ} (h : Realizes S n w) :
    ∃ n' ≤ n, Carries S n' w := by
  obtain ⟨V,W,hV,hW,L,d,-,-,-,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨_,h₂,Site V Hue W,inferInstance,L.graph,srcAt V W,dstAt V W,d,rfl,h₁.distinct,
    h₁.positive,fun v hs ht => ?_,h₃,h₄⟩
  convert h₁.degree v hs ht

theorem Carries.mono {S : ℕ → Prop} {n w w' : ℕ} (h : Carries S n w) (hw : w ≤ w') :
    Carries S n w' := by
  obtain ⟨X,hX,G,s,t,d,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  exact ⟨X,hX,G,s,t,d,h₁,h₂,h₃,h₄,h₅.mono hw,h₆⟩

theorem Carries.six_le {S : ℕ → Prop} {n w : ℕ} (h : Carries S n w) : 6 ≤ n := by
  obtain ⟨X,hX,G,s,t,d,rfl,h₂,-⟩ := h
  have := Fintype.card_le_of_injective _ h₂
  simpa [Hue] using this

end
end FullCuts
