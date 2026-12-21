import Flow.Circuit

/-! Realizing repeated positive exact-one equations with simple unit links. -/

namespace FullCuts
open Finset Function
noncomputable section

open scoped Classical

namespace Plan
variable {H J : Type} [Fintype H] [DecidableEq J] {F : Plan H J}
    {m : ℕ} {x : H → ℕ}

theorem Solves.bounded (g : F.Solves m x) (h) : x h + x (F.τ h) ≤ m := by
  have he (a : H) : a ∈ ({h,F.τ h} : Finset H) → a ∈ fiber F.r (F.r h) := by
    simp only [mem_insert,mem_singleton,fiber,mem_filter,mem_univ,true_and]
    rintro (rfl|rfl)
    · rfl
    exact F.ht _
  have hu := sum_le_sum_of_subset_of_nonneg (f:=x) (show ({h,F.τ h} : Finset H) ⊆
    fiber F.r (F.r h) from fun a => he a) (fun _ _ _ => Nat.zero_le _)
  rwa [sum_pair (F.hn h).symm,g.2] at hu

theorem Solves.le (g : F.Solves m x) (h) : x h ≤ m :=
  (Nat.le_add_right _ _).trans (g.bounded h)

theorem Solves.tau_sum (g : F.Solves m x) (j) : ∑ h ∈ fiber F.r j, x (F.τ h) = m := by
  rw [← g.2 j]
  refine sum_bij' (fun a _ => F.τ a) (fun a _ => F.τ.symm a) ?_ ?_
    (fun a _ => F.τ.symm_apply_apply a) (fun a _ => F.τ.apply_symm_apply a) (fun _ _ => rfl)
  · intro a ha
    simpa [fiber,F.ht] using ha
  intro a ha
  have e : F.r (F.τ.symm a) = F.r a := by simpa using (F.ht (F.τ.symm a)).symm
  simpa [fiber,e] using ha

theorem Solves.rest_sum (g : F.Solves m x) (j s i) :
    ∑ h ∈ fiber F.r j, rest s m (x h) (x (F.τ h)) i = m * pick s (F.width j) i := by
  rw [pick_vec]
  rcases color_cases s i with rfl|rfl|rfl
  · simp only [rest,vec₀,g.2,mul_one]
  · simp only [rest,vec₁]
    have hu : (∑ h ∈ fiber F.r j, (m-x h-x (F.τ h))) + m + m = F.width j * m := by
      calc
        _ = (∑ h ∈ fiber F.r j, (m-x h-x (F.τ h))) +
            (∑ h ∈ fiber F.r j, x (F.τ h)) + (∑ h ∈ fiber F.r j, x h) := by
               rw [g.tau_sum,g.2]
        _ = ∑ _h ∈ fiber F.r j, m := by
          rw [← sum_add_distrib,← sum_add_distrib]
          exact sum_congr rfl fun h _ => by have := g.bounded h; omega
        _ = _ := by simp [width]
    rw [Nat.mul_sub, Nat.mul_comm m (F.width j), ← hu, Nat.mul_two]
    omega
  simp only [rest,vec₂,g.tau_sum,mul_one]

theorem Solves.circuit (g : F.Solves m x) : ∃ u, F.Circuit m u := by
  let z : Tag H → ℕ := fun p => x p.1
  have ht (p) : z (F.turn p) = z p := by
    simp only [z,turn,Equiv.coe_fn_mk]
    split <;> simp [g.1]
  let u : Ports H := Sum.elim
    (fun p => ![front p.2 m (z p),front (p.2+2) m (z p),front (p.2+1) m (z p)])
    (Sum.elim
      (fun p => ![rear (p.2+1) m (z p),rear (p.2+2) m (z p),rear p.2 m (z p)])
      (fun p => ![rear p.2 m (z p),front (p.2+1) m (z (F.shift p)),rest p.2 m (z p) (z (F.shift p))]))
  refine ⟨u,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro (p|p|p) i <;> fin_cases i
    all_goals first | exact front_full _ (g.le _) | exact rear_full _ (g.le _) |
      exact rest_full _ (g.bounded _)
  · rintro (p|p|p)
    · exact (front_iff p.2 (g.le _) (g.le _) (g.le _)).mpr ⟨rfl,rfl⟩
    · exact (rear_iff p.2 (g.le _) (g.le _) (g.le _)).mpr ⟨rfl,rfl⟩
    exact rest_joint p.2 (g.bounded p.1)
  · exact fun p => wired p.2 (g.le p.1)
  · exact fun p => wired (p.2+1) (g.le _)
  · exact fun p => wired (p.2+2) (g.le p.1)
  · intro p
    change Link (p.2+1) m (front _ _ (z p)) (rear (F.turn p).2 _ (z (F.turn p)))
    rw [ht,turn_snd]
    exact wired _ (g.le p.1)
  exact fun j s i => g.rest_sum j s i

variable [Fintype J]

theorem achieves_iff (F : Plan H J) (m : ℕ) :
    Achieves F.network m ↔ ∃ x, F.Solves m x := by
  rw [exact_protocol_iff F.balanced,show F.network = F.wiring.net by rfl,
    Wiring.routing_iff]
  constructor
  · rintro ⟨u,hu⟩
    exact ((F.circuit_iff).mp hu).read
  rintro ⟨x,hx⟩
  obtain ⟨u,hu⟩ := hx.circuit
  exact ⟨u,F.circuit_iff.mpr hu⟩

#print axioms achieves_iff

end Plan

end
end FullCuts
