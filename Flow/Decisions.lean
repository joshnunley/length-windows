import Flow.Ballot
import Flow.Period

/-! Decision and comparison promises at the protocol level. -/
namespace FullCuts

theorem single_exception {A : Type} (f : Formula A) {B : ℕ} (hb : 0 < B) :
    Represents (fun m => m = 0 ∨ B < m ∨ (m = B ∧ ∃ w, Satisfies f w))
      (satCost f [] B (B+1)) := by
  apply (sat_window f [] hb (Nat.succ_pos B) (by omega)).iff
  intro m
  simp only [SatWindow, digits, Nat.add_zero, Nat.succ_le_iff]
  tauto

variable {V W V' W' : Type} [Fintype V] [Fintype W] [Fintype V'] [Fintype W']
    {L : Layers V Hue W} {K : Layers V' Hue W'}

/-- A universal check on bounded scales with given integer witnesses.
    Only the left spectrum needs the atom estimate. -/
theorem bounded_tables (hu : Wiring.Unit L) (hl : Balanced L) (hk : Balanced K) :
    (∀ m, Achieves L m → Achieves K m) ↔
    (∀ m ≤ atomLimit (Fintype.card V), Grid L m → Grid K m) := by
  rw [compare_lengths hu hl hk]
  simp only [exact_protocol_iff hl, exact_protocol_iff hk]

theorem same_spectrum (hu : Wiring.Unit L) (hl : Balanced L)
    (hv : Wiring.Unit K) (hk : Balanced K) :
    (∀ m, Achieves L m ↔ Achieves K m) ↔
    (∀ m ≤ atomLimit (Fintype.card V), Grid L m → Grid K m) ∧
    (∀ m ≤ atomLimit (Fintype.card V'), Grid K m → Grid L m) := by
  rw [← bounded_tables hu hl hk, ← bounded_tables hv hk hl]
  exact ⟨fun h => ⟨fun m => (h m).mp, fun m => (h m).mpr⟩,
    fun h m => ⟨h.1 m, h.2 m⟩⟩

#print axioms single_exception
#print axioms same_spectrum
end FullCuts
