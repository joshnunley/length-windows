import Flow.Protocol

/-! A row with three incoming colors and three distinct outgoing columns. -/

namespace FullCuts
open Finset Function
noncomputable section

abbrev Hue := Fin 3

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]

structure Wiring (V W : Type) where
  col : V → Hue → W
  out : W → Hue → ℕ
  unique : ∀ v, Injective (col v)

namespace Wiring

def hits (D : Wiring V W) (v : V) (w : W) :=
  ∑ j, if D.col v j = w then 1 else 0

def net (D : Wiring V W) : Layers V Hue W :=
  ⟨fun _ _ => 1,D.hits,D.out,fun _ => Fintype.card V⟩

def bill (D : Wiring V W) (z : V → Hue → ℕ) (w : W) : ℕ :=
  ∑ v, ∑ j, if D.col v j = w then z v j else 0

def Unit (L : Layers V Hue W) : Prop :=
  (∀ v i, L.R v i ≤ 1) ∧ (∀ v w, L.M v w ≤ 1) ∧ (∀ w i, L.C w i ≤ 1)

def Routing (D : Wiring V W) (m : ℕ) (u : V → Hue → Hue → ℕ) : Prop :=
  (∀ v j, ∑ i, u v j i = m) ∧ (∀ v i, ∑ j, u v j i = m) ∧
    (∀ w i, D.bill (fun v j => u v j i) w = m * D.out w i)

variable (D : Wiring V W)

omit [Fintype V] [Fintype W] in
theorem hit_one (v : V) (j : Hue) : D.hits v (D.col v j) = 1 := by
  simp [hits,(D.unique v).eq_iff]

omit [Fintype V] [Fintype W] in
theorem hit_zero (v : V) {w} (h : w ∉ Set.range (D.col v)) : D.hits v w = 0 :=
  sum_eq_zero fun j _ => ite_eq_right fun e => h ⟨j,e⟩

omit [Fintype W] in
theorem unit (ho : ∀ w i, D.out w i ≤ 1) : Unit D.net := by
  refine ⟨fun _ _ => le_rfl, fun v w => ?_,ho⟩
  change D.hits v w ≤ 1
  by_cases h : w ∈ Set.range (D.col v)
  · obtain ⟨j,rfl⟩ := h; rw [hit_one]
  rw [hit_zero _ _ h]; decide

theorem balanced (ho : ∀ i, ∑ w, D.out w i = Fintype.card V)
    (hd : ∀ w, D.bill (fun _ _ => 1) w = ∑ i, D.out w i) : Balanced D.net := by
  refine ⟨fun i => by simp [net],?_,hd,ho⟩
  intro v
  simp only [net,hits]
  rw [sum_comm]
  simp

theorem routing_iff (m : ℕ) : Grid D.net m ↔ ∃ u, D.Routing m u := by
  constructor
  · rintro ⟨x,hr,hm,hc⟩
    have hsum (v : V) (i : Hue) (w : W) :
        (∑ j, if D.col v j = w then x v i (D.col v j) else 0) = x v i w := by
      by_cases h : w ∈ Set.range (D.col v)
      · obtain ⟨j,rfl⟩ := h
        simp [(D.unique v).eq_iff]
      have h₀ : ∑ i, x v i w = 0 := by rw [hm]; simp [net,hit_zero _ _ h]
      have h₁ := (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (x v i w))).mp h₀ i (mem_univ _)
      rw [h₁]
      exact sum_eq_zero fun j _ => ite_eq_right fun e => h ⟨j,e⟩
    refine ⟨fun v j i => x v i (D.col v j), ?_,?_,?_⟩
    · intro v j; rw [hm]; simp [net,hit_one]
    · intro v i
      have hh := hr v i
      simp only [net,mul_one] at hh
      conv_rhs => rw [← hh]; arg 2; ext w; rw [← hsum v i w]
      rw [sum_comm (s:=univ) (t:=univ) (f:=fun w j =>
        if D.col v j = w then x v i (D.col v j) else 0)]
      simp
    intro w i
    simpa only [bill,hsum] using (show ∑ v, x v i w = m * D.out w i from hc w i)
  rintro ⟨u,hu,hv,hw⟩
  refine ⟨fun v i w => ∑ j, if D.col v j = w then u v j i else 0,?_,?_,hw⟩
  · intro v i
    rw [sum_comm]
    simp [net,hv]
  intro v w
  rw [sum_comm]
  simp only [net,hits,mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : D.col v j = w <;> simp [h,hu]

end Wiring

end
end FullCuts
