import Flow.Rearrange

/-! Arbitrary deterministic forward codes at the full rates. -/

namespace FullCuts
open Finset Function
noncomputable section

variable {V I W : Type}

/-- A deterministic forward code in terms of the link symbols on each full input.
The implications are locality of the source, row, column and decoder respectively. -/
def Feeds (P : I → Type) (X : V → I → Type) (E : V → W → Type)
    (D : W → I → Type) : Prop :=
  ∃ x : (∀ i, P i) → ∀ v i, X v i,
  ∃ z : (∀ i, P i) → ∀ v w, E v w,
  ∃ y : (∀ i, P i) → ∀ w i, D w i,
    (∀ p q i, p i = q i → ∀ v, x p v i = x q v i) ∧
    (∀ p q v, (∀ i, x p v i = x q v i) → ∀ w, z p v w = z q v w) ∧
    (∀ p q w, (∀ v, z p v w = z q v w) → ∀ i, y p w i = y q w i) ∧
    (∀ p q i, (∀ w, y p w i = y q w i) → p i = q i)

theorem local_equiv {Ω U T : Type} [Fintype U] [Fintype T] {f : Ω → U} {g : Ω → T}
    (hf : Surjective f) (hg : Surjective g) (h : ∀ x y, f x = f y → g x = g y)
    (he : Fintype.card U = Fintype.card T) :
    ∃ e : U ≃ T, ∀ x, e (f x) = g x := by
  choose r hr using hf
  have hh (x) : (g ∘ r) (f x) = g x := h _ _ (hr _)
  have hb : Bijective (g ∘ r) := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,he⟩
    intro t
    obtain ⟨x,rfl⟩ := hg t
    exact ⟨_,hh x⟩
  exact ⟨Equiv.ofBijective _ hb,hh⟩

theorem surj_second {Ω J K : Type} {U : J → K → Type} (o : Ω)
    {f : Ω → ∀ j k, U j k} (h : Surjective f) (k : K) :
    Surjective (fun x j => f x j k) := by
  classical
  intro y
  obtain ⟨p,hp⟩ := h (fun j => update (f o j) k (y j))
  exact ⟨p,funext fun j => by simp [hp]⟩

variable {P : I → Type} {X : V → I → Type} {E : V → W → Type} {D : W → I → Type}
  [Fintype I] [Fintype V] [Fintype W] [∀ i, Fintype (P i)]
  [∀ v i, Fintype (X v i)] [∀ v w, Fintype (E v w)] [∀ w i, Fintype (D w i)]
  {L : Layers V I W} {b : ℕ}

theorem feeds_iff (hl : Balanced L) (hp : ∀ i, Fintype.card (P i) = 2^(b * L.d i))
    (hx : ∀ v i, Fintype.card (X v i) = 2^(b * L.R v i))
    (he : ∀ v w, Fintype.card (E v w) = 2^(b * L.M v w))
    (hd : ∀ w i, Fintype.card (D w i) = 2^(b * L.C w i)) :
    Feeds P X E D ↔ Grid L b := by
  classical
  obtain ⟨hs,hr,hc,ht⟩ := hl
  have h₁ (i) : Fintype.card (P i) = Fintype.card (∀ v, X v i) := by
    rw [hp,product_card (fun v => hx v i),hs]
  have h₂ (v) : Fintype.card (∀ i, X v i) = Fintype.card (∀ w, E v w) := by
    rw [product_card (hx v),product_card (he v),hr]
  have h₃ (w) : Fintype.card (∀ v, E v w) = Fintype.card (∀ i, D w i) := by
    rw [product_card (fun v => he v w),product_card (hd w),hc]
  have h₄ (i) : Fintype.card (∀ w, D w i) = Fintype.card (P i) := by
    rw [product_card (fun w => hd w i),hp,ht]
  rw [← grid_iff hx he hd]
  constructor
  · rintro ⟨x,z,y,hs',hr',hc',ht'⟩
    let a : ∀ i, P i := fun i => (of_binary (hp i)).some
    have hy : Injective y := fun _ _ e => funext fun i => ht' _ _ i fun w => by rw [e]
    have hz : Injective z := fun _ _ e => hy (funext fun w =>
      funext (hc' _ _ w (fun v => by rw [e])))
    have hi : Injective x := fun _ _ e => hz (funext fun v =>
      funext (hr' _ _ v (fun i => by rw [e])))
    have ca : Fintype.card (∀ i, P i) = Fintype.card (∀ v i, X v i) := by
      simp only [Fintype.card_pi,h₁]; rw [prod_comm]
    have cb : Fintype.card (∀ i, P i) = Fintype.card (∀ v w, E v w) :=
      ca.trans (by rw [Fintype.card_pi,Fintype.card_pi]; simp only [h₂])
    have cc : Fintype.card (∀ i, P i) = Fintype.card (∀ w i, D w i) := by
      simp only [Fintype.card_pi,← h₄]; rw [prod_comm]
    have sx := ((Fintype.bijective_iff_injective_and_card x).mpr ⟨hi,ca⟩).2
    have sz := ((Fintype.bijective_iff_injective_and_card z).mpr ⟨hz,cb⟩).2
    have sy := ((Fintype.bijective_iff_injective_and_card y).mpr ⟨hy,cc⟩).2
    choose u hu using fun v => local_equiv (surj_at a sx v) (surj_at a sz v)
      (fun p q e => funext (hr' p q v (congrFun e))) (h₂ v)
    choose g hg using fun w => local_equiv (surj_second a sz w) (surj_at a sy w)
      (fun p q e => funext (hc' p q w (congrFun e))) (h₃ w)
    choose s hh using fun i => local_equiv (surj_at a surjective_id i) (surj_second a sx i)
      (fun p q e => funext (hs' p q i e)) (h₁ i)
    choose t hy' using fun i => local_equiv (surj_second a sy i) (surj_at a surjective_id i)
      (fun p q e => ht' p q i (congrFun e)) (h₄ i)
    refine ⟨u,g,fun i => (s i).symm.trans (t i).symm,fun d w i => ?_⟩
    obtain ⟨p,rfl⟩ := sx d
    have h₅ : (s i).symm (fun v => x p v i) = p i := (s i).symm_apply_eq.mpr (hh i p).symm
    have h₆ : (t i).symm (p i) = fun w => y p w i := (t i).symm_apply_eq.mpr (hy' i p).symm
    simp only [hu,hg,Equiv.trans_apply,h₅,h₆]
  rintro ⟨z,g,y,hg⟩
  let s := fun i => Fintype.equivOfCardEq (h₁ i)
  let x := fun (p : ∀ i, P i) v i => s i (p i) v
  refine ⟨x,fun p v => z v (x p v),fun p w i => y i (s i (p i)) w,
    fun p q i h v => by simp [x,h], fun p q v h w => congrFun (congrArg (z v) (funext h)) w,
    ?_,fun p q i h => (s i).injective ((y i).injective (funext h))⟩
  intro p q w h i
  exact (hg (x p) w i).symm.trans ((congrFun (congrArg (g w) (funext h)) i).trans (hg (x q) w i))

end
end FullCuts
