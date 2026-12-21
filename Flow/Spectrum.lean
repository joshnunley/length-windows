import Flow.Arithmetic

/-! Exact block-length spectra for three-pair undirected multiple unicast. -/

namespace FullCuts
open Finset Function
noncomputable section

theorem Represents.iff {S T : ℕ → Prop} {b} (h : Represents S b) (e : ∀ m, S m ↔ T m) :
    Represents T b := by
  have he : S = T := funext fun m => propext (e m)
  exact he ▸ h

variable {I : Type} [Fintype I]

def budget (g : I → ℕ) := 66 * (2 + (∑ i, (cost (g i) + 2)) + 2 + 1) + 6

/-- All nonnegative integral combinations of the given integers and no
others, with order bounded linearly in the total bit length. -/
theorem generate (g : I → ℕ) :
    Represents (fun m => ∃ a : I → ℕ, m = ∑ i, a i * g i) (budget g) := by
  let b : I ⊕ Unit := .inr ()
  have h := ((build_dot g univ Sum.inl b).both (build_full b)).graph
  apply h.iff
  intro m
  constructor
  · rintro ⟨x,⟨he,_⟩,hf⟩
    exact ⟨fun i => x (.inl i),hf.symm.trans he⟩
  rintro ⟨a,ha⟩
  exact ⟨Sum.elim a (fun _ => m),⟨ha,le_refl _⟩,rfl⟩

theorem generated_monoid (g : I → ℕ) :
    Represents (fun m => m ∈ AddSubmonoid.closure (Set.range g)) (budget g) := by
  apply (generate g).iff
  intro m
  rw [AddSubmonoid.mem_closure_range_iff_of_fintype]
  simp only [smul_eq_mul]

/-- Complete realization of additive submonoids, including the zero submonoid. -/
theorem all_spectra (S : AddSubmonoid ℕ) : ∃ b, Represents (fun m => m ∈ S) b := by
  obtain ⟨s,rfl⟩ := Nat.addSubmonoid_fg S
  have h := generated_monoid (Subtype.val : ↥s → ℕ)
  rw [Subtype.range_coe] at h
  exact ⟨_,h⟩

/-- The least positive successful length can be exponential in graph order
even for simple unit graphs with three disjoint pairs of equal demand. -/
theorem multiples (q : ℕ) :
    Represents (fun m => q ∣ m) (264 * q.log2 + 600) := by
  have h := generate (fun _ : Unit => q)
  rw [show budget (fun _ : Unit => q) = 264 * q.log2 + 600 by simp [budget,cost];ring] at h
  apply h.iff
  intro m
  simp only [Fintype.sum_unique]
  constructor
  · rintro ⟨a,ha⟩; rw [ha]; exact dvd_mul_left _ _
  rintro ⟨a,rfl⟩
  exact ⟨fun _ => a,mul_comm _ _⟩

#print axioms all_spectra
#print axioms multiples


theorem spectrum_iff (S : ℕ → Prop) :
    (∃ b, Represents S b) ↔ S 0 ∧ ∀ m n, S m → S n → S (m+n) := by
  constructor
  · rintro ⟨b,U,W,u,w,L,_,hl,_,_,_,_,h⟩
    have e m := (h m).symm.trans (exact_protocol_iff hl m)
    refine ⟨(e 0).mpr ⟨fun _ _ _ => 0,by simp⟩,fun m n hm hn => ?_⟩
    obtain ⟨a,h₁,h₂,h₃⟩ := (e m).mp hm
    obtain ⟨c,k₁,k₂,k₃⟩ := (e n).mp hn
    apply (e _).mpr
    refine ⟨fun v i j => a v i j + c v i j, ?_,?_,?_⟩
    all_goals simp only [sum_add_distrib,h₁,k₁,h₂,k₂,h₃,k₃,add_mul,implies_true]
  rintro ⟨h₀,h⟩
  let T : AddSubmonoid ℕ :=
    { carrier := {x | S x}
      add_mem' := fun {_ _} hx hy => h _ _ hx hy
      zero_mem' := h₀ }
  exact all_spectra T

#print axioms spectrum_iff

end
end FullCuts
