import Flow.Rearrange

/-! Tables as bit routings in three rounds. -/

namespace FullCuts
open Finset Function
noncomputable section
open scoped Classical

variable {V I W : Type} [Fintype V] [Fintype I] [Fintype W]

/-- Every message bit gets a path through one vertex of each relay layer. In three rounds
the bits move from the sources to the first layer, to the second layer, and to the sinks.
No edge carries more bits than `m` times its capacity. -/
def Routes (L : Layers V I W) (m : ℕ) : Prop :=
  ∃ r : ∀ i, Fin (m * L.d i) → V × W,
    (∀ v i, (univ.filter fun k => (r i k).1 = v).card ≤ m * L.R v i) ∧
    (∀ v w, ∑ i, (univ.filter fun k => r i k = (v,w)).card ≤ m * L.M v w) ∧
    ∀ w i, (univ.filter fun k => (r i k).2 = w).card ≤ m * L.C w i

omit [Fintype V] in
theorem card_fst {K : Type} [Fintype K] (r : K → V × W) (v : V) :
    (univ.filter fun k => (r k).1 = v).card = ∑ w, (univ.filter fun k => r k = (v,w)).card := by
  rw [card_eq_sum_card_fiberwise (f:=fun k => (r k).2) (t:=univ)
    fun _ _ => mem_coe.mpr (mem_univ _)]
  refine sum_congr rfl fun w _ => congrArg card ?_
  ext k
  simp [Prod.ext_iff]

omit [Fintype W] in
theorem card_snd {K : Type} [Fintype K] (r : K → V × W) (w : W) :
    (univ.filter fun k => (r k).2 = w).card = ∑ v, (univ.filter fun k => r k = (v,w)).card := by
  rw [card_eq_sum_card_fiberwise (f:=fun k => (r k).1) (t:=univ)
    fun _ _ => mem_coe.mpr (mem_univ _)]
  refine sum_congr rfl fun v _ => congrArg card ?_
  ext k
  simp [Prod.ext_iff,and_comm]

theorem card_all {K : Type} [Fintype K] (r : K → V × W) :
    ∑ v, ∑ w, (univ.filter fun k => r k = (v,w)).card = Fintype.card K := by
  rw [← card_univ,card_eq_sum_card_fiberwise (f:=r) (t:=univ) fun _ _ => mem_coe.mpr (mem_univ _),
    Fintype.sum_prod_type]

/-- For balanced capacities a table is the same as a bit routing. -/
theorem routes_iff {L : Layers V I W} (hl : Balanced L) (m : ℕ) : Routes L m ↔ Grid L m := by
  constructor
  · rintro ⟨r,h₁,h₂,h₃⟩
    let a (v : V) (i : I) (w : W) := (univ.filter fun k => r i k = (v,w)).card
    have ht (i) : ∑ v, ∑ w, a v i w = m * L.d i := by
      rw [card_all,Fintype.card_fin]
    have h₁' (v i) : ∑ w, a v i w ≤ m * L.R v i := (card_fst (r i) v).ge.trans (h₁ v i)
    have h₃' (w i) : ∑ v, a v i w ≤ m * L.C w i := (card_snd (r i) w).ge.trans (h₃ w i)
    refine ⟨a,fun v i => ?_,fun v w => ?_,fun w i => ?_⟩
    · refine (sum_eq_sum_iff_of_le fun v _ => h₁' v i).mp ?_ v (mem_univ _)
      rw [ht,← mul_sum,hl.1]
    · have h : ∑ p : V × W, ∑ i, a p.1 i p.2 = ∑ p : V × W, m * L.M p.1 p.2 := by
        rw [sum_comm,Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type,ht,← mul_sum]
        simp only [← hl.2.1]
        rw [sum_comm]
        simp only [hl.1]
      exact (sum_eq_sum_iff_of_le fun p _ => h₂ p.1 p.2).mp h (v,w) (mem_univ _)
    refine (sum_eq_sum_iff_of_le fun w _ => h₃' w i).mp ?_ w (mem_univ _)
    rw [sum_comm,ht,← mul_sum,hl.2.2.2]
  rintro ⟨a,h₁,h₂,h₃⟩
  have ht (i) : Fintype.card (Σ p : V × W, Fin (a p.1 i p.2)) = Fintype.card (Fin (m * L.d i)) := by
    rw [Fintype.card_sigma,Fintype.sum_prod_type]
    simp only [Fintype.card_fin,h₁,← mul_sum,hl.1]
  let e (i) := (Fintype.equivOfCardEq (ht i)).symm
  let r (i) (k : Fin (m * L.d i)) : V × W := (e i k).1
  have hr (v i w) : (univ.filter fun k => r i k = (v,w)).card = a v i w := by
    have h : (univ.filter fun k => r i k = (v,w)).card =
        (univ.filter fun q : Σ p : V × W, Fin (a p.1 i p.2) => q.1 = (v,w)).card :=
      card_bij (fun k _ => e i k) (fun k hk => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2⟩)
        (fun _ _ _ _ h => (e i).injective h) fun q hq =>
          ⟨(e i).symm q,mem_filter.mpr ⟨mem_univ _,by
            simp only [r,Equiv.apply_symm_apply]; exact (mem_filter.mp hq).2⟩,by simp⟩
    rw [h,← Fintype.card_fin (a v i w)]
    refine (card_bij (s:=univ) (fun (j : Fin (a v i w)) _ =>
      (⟨(v,w),j⟩ : Σ p : V × W, Fin (a p.1 i p.2))) (by simp) (by simp) ?_).symm
    rintro ⟨p,j⟩ hp
    obtain rfl := (mem_filter.mp hp).2
    exact ⟨j,mem_univ _,rfl⟩
  refine ⟨r,fun v i => ?_,fun v w => ?_,fun w i => ?_⟩
  · rw [card_fst]
    simp only [hr,h₁,le_refl]
  · simp only [hr,h₂,le_refl]
  rw [card_snd]
  simp only [hr,h₃,le_refl]

end
end FullCuts
