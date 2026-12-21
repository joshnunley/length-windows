import Flow.Cartesian

/-! Cardinal products and an exact binary routing grid. -/

namespace FullCuts
open Finset Function
noncomputable section

structure Layers (V I W : Type) where
  R : V → I → ℕ
  M : V → W → ℕ
  C : W → I → ℕ
  d : I → ℕ

variable {V I W : Type}

def Balanced [Fintype V] [Fintype I] [Fintype W] (L : Layers V I W) : Prop :=
  (∀ i, ∑ v, L.R v i = L.d i) ∧ (∀ v, ∑ i, L.R v i = ∑ w, L.M v w) ∧
  (∀ w, ∑ v, L.M v w = ∑ i, L.C w i) ∧ (∀ i, ∑ w, L.C w i = L.d i)

def Grid [Fintype V] [Fintype I] [Fintype W] (L : Layers V I W) (b : ℕ) : Prop :=
  ∃ a : V → I → W → ℕ, (∀ v i, ∑ w, a v i w = b * L.R v i) ∧
    (∀ v w, ∑ i, a v i w = b * L.M v w) ∧ (∀ w i, ∑ v, a v i w = b * L.C w i)

/-- Three bijections at each of the intermediate and terminal layers.
The composite carries each color separately. -/
def Rearranges (X : V → I → Type) (E : V → W → Type) (D : W → I → Type) : Prop :=
  ∃ z : ∀ v, (∀ i, X v i) ≃ (∀ w, E v w),
  ∃ g : ∀ w, (∀ v, E v w) ≃ (∀ i, D w i),
  ∃ y : ∀ i, (∀ v, X v i) ≃ (∀ w, D w i),
    ∀ (a : ∀ v i, X v i) w i, g w (fun v => z v (a v) w) i = y i (fun v => a v i) w

def Factor (V I W : Type) [Fintype V] [Fintype I] [Fintype W]
    (X : V → I → Type) (E : V → W → Type) (D : W → I → Type)
    [∀ v i, Fintype (X v i)] [∀ v w, Fintype (E v w)] [∀ w i, Fintype (D w i)] : Prop :=
  ∃ m : V → I → W → ℕ,
    (∀ v i, Fintype.card (X v i) = ∏ w, m v i w) ∧
    (∀ v w, Fintype.card (E v w) = ∏ i, m v i w) ∧
    (∀ w i, Fintype.card (D w i) = ∏ v, m v i w)

variable [Fintype V] [Fintype I] [Fintype W]
    {X : V → I → Type} {E : V → W → Type} {D : W → I → Type}
    [∀ v i, Fintype (X v i)] [∀ v w, Fintype (E v w)] [∀ w i, Fintype (D w i)]

theorem Rearranges.factor (h : Rearranges X E D) (a : ∀ v i, X v i) :
    Factor V I W X E D := by
  obtain ⟨z,g,y,he⟩ := h
  apply cartesian a z y
  intro w x x'
  simp only [← he]
  exact ⟨fun h i => congrFun (congrArg (g w) (funext h)) i,
    fun h v => congrFun ((g w).injective (funext h)) v⟩

theorem Factor.rearranges (h : Factor V I W X E D) : Rearranges X E D := by
  classical
  obtain ⟨m,hx,he,hd⟩ := h
  let A v i w := Fin (m v i w)
  let u : ∀ v i, X v i ≃ (∀ w, A v i w) := fun v i =>
    Fintype.equivOfCardEq (by simp [Fintype.card_pi,A,hx])
  let b : ∀ v w, (∀ i, A v i w) ≃ E v w := fun v w =>
    Fintype.equivOfCardEq (by simp [Fintype.card_pi,A,he])
  let d : ∀ i w, (∀ v, A v i w) ≃ D w i := fun i w =>
    Fintype.equivOfCardEq (by simp [Fintype.card_pi,A,hd])
  let z := fun v => ((Equiv.piCongrRight (u v)).trans (Equiv.piComm (A v))).trans
    (Equiv.piCongrRight (b v))
  let g := fun w => ((Equiv.piCongrRight fun v => (b v w).symm).trans
    (Equiv.piComm fun v i => A v i w)).trans (Equiv.piCongrRight fun i => d i w)
  let y := fun i => ((Equiv.piCongrRight fun v => u v i).trans
    (Equiv.piComm fun v w => A v i w)).trans (Equiv.piCongrRight (d i))
  refine ⟨z,g,y,fun a w i => ?_⟩
  change d i w (fun v => (b v w).symm (b v w (fun j => u v j (a v j) w)) i)
    = d i w (fun v => u v i (a v i) w)
  simp only [Equiv.symm_apply_apply]

theorem exponent {J : Type} [Fintype J] (f : J → ℕ) {m : ℕ} (h : 2^m = ∏ j, f j) :
    ∑ j, (f j).factorization 2 = m := by
  have hn : ∏ j, f j ≠ 0 := by rw [← h]; positivity
  rw [← Nat.factorization_prod_apply (prod_ne_zero_iff.mp hn), ← h, Nat.prime_two.factorization_pow]
  simp


variable {L : Layers V I W} {b : ℕ}

theorem of_binary {U : Type} [Fintype U] {m : ℕ} (h : Fintype.card U = 2^m) : Nonempty U :=
  Fintype.card_pos_iff.mp (by rw [h]; positivity)

theorem grid_iff (hx : ∀ v i, Fintype.card (X v i) = 2^(b * L.R v i))
    (he : ∀ v w, Fintype.card (E v w) = 2^(b * L.M v w))
    (hd : ∀ w i, Fintype.card (D w i) = 2^(b * L.C w i)) :
    Rearranges X E D ↔ Grid L b := by
  classical
  constructor
  · intro h
    obtain ⟨m,hu,hv,hw⟩ := h.factor (fun v i => (of_binary (hx v i)).some)
    refine ⟨fun v i w => (m v i w).factorization 2, ?_, ?_, ?_⟩
    · exact fun v i => exponent _ ((hx v i).symm.trans (hu v i))
    · exact fun v w => exponent _ ((he v w).symm.trans (hv v w))
    exact fun w i => exponent _ ((hd w i).symm.trans (hw w i))
  rintro ⟨m,hu,hv,hw⟩
  apply Factor.rearranges
  refine ⟨fun v i w => 2^(m v i w), ?_, ?_, ?_⟩
  · intro v i; rw [hx,prod_pow_eq_pow_sum,hu]
  · intro v w; rw [he,prod_pow_eq_pow_sum,hv]
  intro w i; rw [hd,prod_pow_eq_pow_sum,hw]

theorem product_card {J : Type} [Fintype J] [DecidableEq J] {U : J → Type}
    [∀ j, Fintype (U j)] {r : J → ℕ} (h : ∀ j, Fintype.card (U j) = 2^(b * r j)) :
    Fintype.card (∀ j, U j) = 2^(b * ∑ j, r j) := by
  simp only [Fintype.card_pi,h,prod_pow_eq_pow_sum,mul_sum]

end
end FullCuts
