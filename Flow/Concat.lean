import Flow.Embed

/-! Running one protocol after another. The feasible lengths of every network form an
additive submonoid. -/

namespace FullCuts
open Finset Function
noncomputable section
open scoped Classical

variable {V I : Type} {c : V → V → ℕ} {s t : I → V} {P Q : I → Type} {m n : ℕ}

theorem Delivers.congr (e : ∀ i, Q i ≃ P i) (h : Delivers c s t P m) : Delivers c s t Q m := by
  obtain ⟨k,U,hU⟩ := h
  refine ⟨k,⟨U.src,U.dst,U.size,fun p => U.run fun i => e i (p i),fun p q a h₁ h₂ => ?_,
    fun p q i h₁ h₂ => ?_⟩,hU⟩
  · exact U.causal _ _ a (fun i hi => congrArg (e i) (h₁ i hi)) h₂
  exact (e i).injective (U.dec _ _ i (fun j hj => congrArg (e j) (h₁ j hj)) h₂)

/-- Two protocols in sequence deliver pairs of messages. No sink is also a source. -/
theorem Delivers.both (hst : ∀ i j, s j ≠ t i) (h : Delivers c s t P m) (h' : Delivers c s t Q n) :
    Delivers c s t (fun i => P i × Q i) (m + n) := by
  obtain ⟨k,U,hU⟩ := h
  obtain ⟨l,U',hU'⟩ := h'
  let size : Fin k ⊕ Fin l → ℕ := Sum.elim U.size U'.size
  let out : (∀ i, P i × Q i) → ∀ a, Fin (size a) := fun p a =>
    match a with
    | .inl a => U.run (fun i => (p i).1) a
    | .inr a => U'.run (fun i => (p i).2) a
  refine serialize (Sum.elim (fun a : Fin k => (a:ℕ)) fun a : Fin l => k + a)
    (Sum.elim U.src U'.src)
    (Sum.elim U.dst U'.dst) size out ?_ ?_ ?_
  · rintro p q (a | a) h₁ h₂
    · exact U.causal _ _ a (fun i hi => congrArg Prod.fst (h₁ i hi))
        fun b hb hd => h₂ (.inl b) hb hd
    exact U'.causal _ _ a (fun i hi => congrArg Prod.snd (h₁ i hi))
      fun b hb hd => h₂ (.inr b) (Nat.add_lt_add_left hb k) hd
  · intro p q i h
    exact Prod.ext (U.dec _ _ i (fun j hj => absurd hj (hst i j)) fun b hb => h (.inl b) hb)
      (U'.dec _ _ i (fun j hj => absurd hj (hst i j)) fun b hb => h (.inr b) hb)
  intro u v
  have h₁ := hU u v
  have h₂ := hU' u v
  rw [Protocol.uses,prod_filter] at h₁ h₂
  rw [prod_filter,Fintype.prod_sum_type,add_mul,pow_add]
  exact Nat.mul_le_mul h₁ h₂

theorem Feasible.add {d : I → ℕ} (hst : ∀ i j, s j ≠ t i) (h : Feasible c s t d m)
    (h' : Feasible c s t d n) : Feasible c s t d (m + n) := by
  refine (Delivers.both hst h h').congr fun i => ?_
  exact (finCongr (by rw [add_mul,pow_add])).trans finProdFinEquiv.symm

/-- The spectrum of a network whose sinks are not sources. -/
def spectrum (c : V → V → ℕ) (s t : I → V) (d : I → ℕ) (hst : ∀ i j, s j ≠ t i) :
    AddSubmonoid ℕ where
  carrier := {m | Feasible c s t d m}
  zero_mem' := feasible_zero c s t d
  add_mem' := fun h h' => h.add hst h'

end
end FullCuts
