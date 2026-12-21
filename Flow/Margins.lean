import Flow.Rotate

/-! Column sums for the three rotated copies. -/

namespace FullCuts
open Finset Function
noncomputable section

open scoped Classical

namespace Plan
variable {H J : Type} [Fintype H] [Fintype J] [DecidableEq J] (F : Plan H J)

def group (z : Row H → Hue → ℕ) : Col H J → ℕ
  | .inl p => z (P p) 0 + z (V p) 0
  | .inr (.inl p) => z (V p) 1 + z (N (F.shift p)) 0
  | .inr (.inr (.inl p)) => z (P p) 1 + z (N p) 1
  | .inr (.inr (.inr (.inl p))) => z (P p) 2 + z (N (F.turn p)) 2
  | .inr (.inr (.inr (.inr p))) =>
    ∑ h ∈ fiber F.r p.1, z (V (h,p.2)) 2

omit [Fintype J] in
theorem bill_eq (z : Row H → Hue → ℕ) (w) : F.wiring.bill z w = F.group z w := by
  rcases w with p|p|p|p|p
  all_goals simp [Wiring.bill,Fintype.sum_sum_type,Fin.sum_univ_three,Hue,
    wiring,port,A,B,C,D,E,P,N,V,group,sum_add_distrib,Equiv.symm_apply_eq]
  · exact add_comm _ _
  rcases p with ⟨j,i⟩
  rw [Fintype.sum_prod_type]
  simp [fiber,sum_filter,ite_and]

theorem pair_sum (s) : ∑ i : Hue, pair s i = 2 := by
  fin_cases s <;> decide

theorem pick_sum (s : Hue) {d : ℕ} (h : d = 2 ∨ d = 3) : ∑ i, pick s d i = d := by
  rcases h with rfl|rfl <;> fin_cases s <;> decide

theorem rotation (i s : Hue) : ∑ t : Hue, pair (t+s) i = 2 := by
  fin_cases i <;> fin_cases s <;> decide

theorem pick_rotation (i : Hue) {d : ℕ} (h : d = 2 ∨ d = 3) : ∑ s, pick s d i = d := by
  rcases h with rfl|rfl <;> fin_cases i <;> decide

omit [Fintype J] in
theorem col_total (w) : F.wiring.bill (fun _ _ => 1) w = ∑ i, F.wiring.out w i := by
  rw [bill_eq]
  rcases w with p|p|p|p|p <;> simp [wiring,quota,group,pair_sum,pick_sum _ (F.size _),width]

theorem sum_width : ∑ j, F.width j = Fintype.card H := by
  have he (j) : F.width j = ∑ h, if F.r h = j then 1 else 0 := by
    rw [← sum_filter];simp [fiber,width]
  simp only [he]
  rw [sum_comm]
  simp

theorem out_total (i) : ∑ w, F.wiring.out w i = Fintype.card (Row H) := by
  have e (s : Hue) : ∑ p : Tag H, pair (p.2+s) i = Fintype.card H * 2 := by
    rw [Fintype.sum_prod_type]
    simp [rotation]
  have e₀ : ∑ p : Tag H, pair p.2 i = Fintype.card H * 2 := by simpa using e 0
  have q : ∑ p : Tag J, pick p.2 (F.width p.1) i = Fintype.card H := by
    rw [Fintype.sum_prod_type,← F.sum_width]
    exact sum_congr rfl fun j _ => pick_rotation _ (F.size j)
  simp only [Fintype.sum_sum_type, wiring, quota,e,e₀,q]
  simp [Row,Tag,Hue]; ring

theorem balanced : Balanced F.network :=
  F.wiring.balanced F.out_total F.col_total

end Plan

end
end FullCuts
