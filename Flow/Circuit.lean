import Flow.Margins
import Flow.Switches

/-! Read the original equations in every feasible allocation. -/

namespace FullCuts
open Finset Function
noncomputable section

open scoped Classical

abbrev Ports (H : Type) := Row H → Hue → Mix

namespace Plan
variable {H J : Type} [Fintype H] [DecidableEq J] (F : Plan H J)

structure Circuit (m : ℕ) (u : Ports H) : Prop where
  full : ∀ v j, Full m (u v j)
  joint : ∀ v, Joint m (u v 0) (u v 1) (u v 2)
  a : ∀ p, Link p.2 m (u (P p) 0) (u (V p) 0)
  b : ∀ p, Link (p.2+1) m (u (V p) 1) (u (N (F.shift p)) 0)
  c : ∀ p, Link (p.2+2) m (u (P p) 1) (u (N p) 1)
  d : ∀ p, Link (p.2+1) m (u (P p) 2) (u (N (F.turn p)) 2)
  eqn : ∀ j s i, ∑ h ∈ fiber F.r j, u (V (h,s)) 2 i = m * pick s (F.width j) i

theorem circuit_iff {m} {u : Ports H} : F.wiring.Routing m u ↔ F.Circuit m u := by
  constructor
  · rintro ⟨h,j,g⟩
    simp only [F.bill_eq] at g
    refine ⟨h,?_,fun p => g (A p),fun p => g (B p),fun p => g (C p),fun p => g (D p),
      fun j s => g (E (j,s))⟩
    intro v i
    simpa only [Fin.sum_univ_three] using j v i
  intro h
  refine ⟨h.full,fun v i => ?_,?_⟩
  · rw [Fin.sum_univ_three]
    exact h.joint v i
  intro w i
  rw [F.bill_eq]
  rcases w with p|p|p|p|⟨j,s⟩
  · exact h.a p i
  · exact h.b p i
  · exact h.c p i
  · exact h.d p i
  exact h.eqn j s i

@[simp] theorem shift_snd (p) : (F.shift p).2 = p.2 := rfl
@[simp] theorem inv_shift_snd (p) : (F.shift.symm p).2 = p.2 := rfl
@[simp] theorem turn_snd (p) : (F.turn p).2 = p.2 + 1 := rfl
@[simp] theorem inv_turn_snd (p) : (F.turn.symm p).2 = p.2 + 2 := rfl

theorem propagate {x : Tag H → ℕ} (h : ∀ p, x (F.turn p) = x p) :
    (∀ p, x p = x (p.1,0)) ∧ ∀ a, x (F.σ a,0) = x (a,0) := by
  have h₁ (a : H) : x (a,1) = x (a,0) := h (a,0)
  have h₂ (a : H) : x (a,2) = x (a,0) := (h (a,1)).trans (h₁ a)
  refine ⟨?_,fun a => (h (a,2)).trans (h₂ a)⟩
  rintro ⟨a,i⟩
  fin_cases i
  · rfl
  · exact h₁ _
  exact h₂ _

variable {F} {m : ℕ} {u : Ports H}

theorem Circuit.read (g : F.Circuit m u) : ∃ x, F.Solves m x := by
  choose a ha hpa hva using fun p => decode (g.full _ _) (g.a p)
  choose b hb hvb hnb using fun p => decode (g.full _ _) (g.b p)
  choose c hc hpc hnc using fun p => decode (g.full _ _) (g.c p)
  choose d hd hpd hnd using fun p => decode (g.full _ _) (g.d p)
  have hp (p) : a p = c p ∧ c p = d p := by
    have H := g.joint (P p)
    rw [hpa,hpc,hpd] at H
    exact (front_iff _ (ha _) (hc _) (hd _)).mp H
  have hn (p) : b (F.shift.symm p) = c p ∧ c p = d (F.turn.symm p) := by
    have h₁ := hnb (F.shift.symm p)
    have h₂ := hnd (F.turn.symm p)
    simp only [Equiv.apply_symm_apply,inv_shift_snd,inv_turn_snd,flip₁] at h₁ h₂
    have H := g.joint (N p)
    rw [h₁,hnc,h₂] at H
    exact (rear_iff _ (hb _) (hc _) (hd _)).mp H
  have eq (p) : c (F.turn p) = c p := by
    rw [(hn _).2,Equiv.symm_apply_apply,← (hp p).2]
  have read (p) : u (V p) 2 p.2 = c p := by
    have H := g.joint (V p)
    rw [hva,hvb] at H
    exact (left_recovered (ha _) H).trans (hp p).1
  refine ⟨fun h => c (h,0),(F.propagate eq).2,fun j => ?_⟩
  have hh := g.eqn j 0 0
  rw [pick_vec,vec₀,mul_one] at hh
  exact (sum_congr rfl fun h _ => (read (h,0)).symm).trans hh

end Plan

end
end FullCuts
