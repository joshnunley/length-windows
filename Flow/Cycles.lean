import Flow.Realize

/-! Permutations whose cycles are precisely the occurrences of each variable. -/

namespace FullCuts
open Finset Function
noncomputable section

variable {H J : Type}

/-- Insert a fresh occurrence next to a previous occurrence of the same variable. -/
theorem cycles_on (f : H → J) (S : Finset H) :
    ∃ σ : Equiv.Perm H, (∀ i ∉ S, σ i = i) ∧ (∀ i, f (σ i) = f i) ∧
      ∀ x : H → ℕ, (∀ i, x (σ i) = x i) → ∀ a ∈ S, ∀ b ∈ S, f a = f b → x a = x b := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨σ,he,hf,hc⟩ := ih
    have h₀ := he _ ha
    by_cases ex : ∃ b ∈ S, f b = f a
    · obtain ⟨b,hb,h⟩ := ex
      refine ⟨(Equiv.swap a b).trans σ, ?_, ?_, ?_⟩
      · intro i hi
        simp only [mem_insert,not_or] at hi
        have hn : i ≠ b := fun h => hi.2 (h.symm ▸ hb)
        rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hi.1 hn,he _ hi.2]
      · intro i
        rw [Equiv.trans_apply,hf]
        by_cases hu : i = a
        · simp [hu,h]
        by_cases hv : i = b
        · simp [hv,h]
        rw [Equiv.swap_apply_of_ne_of_ne hu hv]
      intro x hx
      have h₁ : x a = x b := by simpa [h₀] using hx b
      have h₂ : x (σ b) = x a := by simpa using hx a
      have hσ (i) : x (σ i) = x i := by
        by_cases hu : i = a
        · rw [hu,h₀]
        by_cases hv : i = b
        · rw [hv,h₂,h₁]
        simpa [Equiv.swap_apply_of_ne_of_ne hu hv] using hx i
      intro i hi j hj hij
      rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with e|hj
      · rw [e]
      · exact h₁.trans (hc x hσ _ hb j hj (h.trans hij))
      · subst j
        exact (hc x hσ i hi _ hb (hij.trans h.symm)).trans h₁.symm
      exact hc x hσ _ hi _ hj hij
    refine ⟨σ,fun i h => he i (fun hi => h (mem_insert_of_mem hi)),hf,?_⟩
    intro x hx i hi j hj hij
    rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with e|hj
    · rw [e]
    · exact (ex ⟨j,hj,hij.symm⟩).elim
    · exact (ex ⟨i,hi,hij.trans (congrArg f e)⟩).elim
    exact hc x hx _ hi _ hj hij

theorem cycles [Fintype H] (f : H → J) :
    ∃ σ : Equiv.Perm H, ∀ x : H → ℕ,
      (∀ i, x (σ i) = x i) ↔ ∃ y : J → ℕ, ∀ i, x i = y (f i) := by
  classical
  obtain ⟨σ,_,hf,hc⟩ := cycles_on f univ
  refine ⟨σ,fun x => ⟨fun hx => ?_,?_⟩⟩
  · let y := fun j => if h : ∃ i, f i = j then x h.choose else 0
    refine ⟨y,fun i => ?_⟩
    have hi : ∃ k, f k = f i := ⟨i,rfl⟩
    unfold y
    rw [dite_eq_left hi]
    exact hc x hx i (mem_univ _) _ (mem_univ _) hi.choose_spec.symm
  rintro ⟨y,hy⟩ i
  rw [hy,hy,hf]

theorem scramble [Fintype H] [DecidableEq J] (r : H → J)
    (h : ∀ j, 2 ≤ (fiber r j).card) :
    ∃ τ : Equiv.Perm H, (∀ i, r (τ i) = r i) ∧ ∀ i, τ i ≠ i := by
  classical
  obtain ⟨τ,_,hr,hc⟩ := cycles_on r univ
  refine ⟨τ,hr,fun i e => ?_⟩
  obtain ⟨j,hj,hneq⟩ := exists_mem_ne (show 1 < (fiber r (r i)).card from h _) i
  have h₀ : r j = r i := (mem_filter.mp hj).2
  let x : H → ℕ := fun u => if u = i then 1 else 0
  have h₁ (u) : x (τ u) = x u := by
    have hu : τ u = i ↔ u = i := by
      exact ⟨fun l => τ.injective (l.trans e.symm),fun l => (congrArg τ l).trans e⟩
    simp [x,hu]
  have h₂ := hc x h₁ _ (mem_univ _) _ (mem_univ _) h₀
  simp [x,hneq] at h₂

end
end FullCuts
