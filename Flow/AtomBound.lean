import Flow.SparseTable

/-! Upper bounds on the shortest length and all indispensable lengths. -/

namespace FullCuts
open Finset Function
noncomputable section

open Entries SmallGrids

variable {V W : Type} [Fintype V] [Fintype W] {L : Layers V Hue W} {m : ℕ}

def height (n : ℕ) := 4 ^ (9 * n + 1)
def atomLimit (n : ℕ) := (9 * n + 1) * height n

theorem first_bound (hu : Wiring.Unit L) (hl : Balanced L)
    (he : Achieves L m) (hm : 0 < m) :
    ∃ a, 0 < a ∧ a ≤ height (Fintype.card V) ∧ Achieves L a := by
  classical
  obtain ⟨x,hx,hxm⟩ := (ray_iff L m).mp ((exact_protocol_iff hl _).mp he)
  have hi : 0 < natVec x none := Nat.cast_pos.mpr (hxm.symm ▸ hm)
  obtain ⟨u,hp,hb,hr,_⟩ := short (small_all L hu hl) hx hi
  exact ⟨_,hp,hb.trans (Nat.pow_le_pow_right (by decide) (index_size L hu hl)),
    (exact_protocol_iff hl _).mpr (table_from_ray L hr)⟩

theorem split_length (hu : Wiring.Unit L) (hl : Balanced L)
    (he : Achieves L m) (hm : atomLimit (Fintype.card V) < m) :
    ∃ a b, m = a+b ∧ 0 < a ∧ 0 < b ∧ Achieves L a ∧ Achieves L b := by
  classical
  obtain ⟨x,hx,hxm⟩ := (ray_iff L m).mp ((exact_protocol_iff hl _).mp he)
  have hb := index_size L hu hl
  have h' : Fintype.card (Index L) * 4 ^ Fintype.card (Index L) < x none := by
    rw [hxm]
    exact lt_of_le_of_lt (Nat.mul_le_mul hb (Nat.pow_le_pow_right (by decide) hb)) hm
  obtain ⟨u,v,rfl,ha,hb',hp,hq⟩ := split_large (small_all L hu hl) hx h'
  exact ⟨_,_,hxm.symm,hp,hq,(exact_protocol_iff hl _).mpr (table_from_ray L ha),
    (exact_protocol_iff hl _).mpr (table_from_ray L hb')⟩

theorem add_length {a b : ℕ} (hl : Balanced L) (ha : Achieves L a)
    (hb : Achieves L b) : Achieves L (a+b) := by
  obtain ⟨x,h₁,h₂,h₃⟩ := (exact_protocol_iff hl a).mp ha
  obtain ⟨y,k₁,k₂,k₃⟩ := (exact_protocol_iff hl b).mp hb
  apply (exact_protocol_iff hl _).mpr
  refine ⟨fun v i j => x v i j + y v i j, ?_,?_,?_⟩
  all_goals simp only [sum_add_distrib,h₁,k₁,h₂,k₂,h₃,k₃,add_mul,implies_true]

/-- To compare two infinite spectra it suffices to look up to an explicit
singly exponential cutoff determined just by the first network. -/
theorem compare_lengths {V' W' : Type} [Fintype V'] [Fintype W'] {L' : Layers V' Hue W'}
    (hu : Wiring.Unit L) (hl : Balanced L) (hl' : Balanced L') :
    (∀ m, Achieves L m → Achieves L' m) ↔
      ∀ m ≤ atomLimit (Fintype.card V), Achieves L m → Achieves L' m := by
  refine ⟨fun h m _ => h m,?_⟩
  intro h m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro he
    by_cases hm : m ≤ atomLimit (Fintype.card V)
    · exact h m hm he
    obtain ⟨a,b,rfl,hp,hq,ha,hb⟩ := split_length hu hl he (by omega)
    exact add_length hl' (ih a (by omega) ha) (ih b (by omega) hb)

#print axioms first_bound
#print axioms compare_lengths

end
end FullCuts
