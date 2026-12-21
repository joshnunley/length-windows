import Mathlib

/-! Product rigidity by freezing all rows except one, and then all colors except one. -/

namespace FullCuts
open Finset Function
noncomputable section

variable {I V W : Type} {A : V → I → Type} {B : V → Type} {C : I → Type}

/-- A partition of a finite matrix that is a product on both axes. -/
def Match (Z : ∀ v, (∀ i, A v i) → B v) (Y : ∀ i, (∀ v, A v i) → C i) : Prop :=
  ∀ x x' : ∀ v i, A v i, (∀ v, Z v (x v) = Z v (x' v)) ↔
    ∀ i, Y i (fun v => x v i) = Y i (fun v => x' v i)

variable {Z : ∀ v, (∀ i, A v i) → B v} {Y : ∀ i, (∀ v, A v i) → C i}

theorem Match.swap (h : Match Z Y) : Match (A:=fun i v => A v i) Y Z :=
  fun x x' => (h (fun v i => x i v) (fun v i => x' i v)).symm

section Freezing
variable [DecidableEq V] [DecidableEq I]

def cell (a : ∀ v i, A v i) (Z : ∀ v, (∀ i, A v i) → B v) (v : V) (i : I) (t : A v i) : B v :=
  Z v (update (a v) i t)

def other (a : ∀ v i, A v i) (Y : ∀ i, (∀ v, A v i) → C i) (v : V) (i : I) (t : A v i) : C i :=
  Y i (update (fun w => a w i) v t)

omit [DecidableEq I] in
theorem Match.freeze (h : Match Z Y) (a : ∀ v i, A v i) (v : V) (x x' : ∀ i, A v i) :
    Z v x = Z v x' ↔ ∀ i, other a Y v i (x i) = other a Y v i (x' i) := by
  have hu (t : ∀ i, A v i) (i : I) :
      (fun w => update a v t w i) = update (fun w => a w i) v (t i) := by
    ext w
    by_cases e : w = v
    · subst w; simp
    simp [e]
  have hm := h (update a v x) (update a v x')
  simp only [hu] at hm
  refine Iff.trans ?_ hm
  constructor
  · intro e w
    by_cases hg : w = v
    · subst w; simpa
    simp [hg]
  intro he
  simpa using he v

theorem Match.single (h : Match Z Y) (a : ∀ v i, A v i) (v : V) (i : I) (t u : A v i) :
    cell a Z v i t = cell a Z v i u ↔ other a Y v i t = other a Y v i u := by
  unfold cell
  rw [h.freeze a]
  constructor
  · intro he
    simpa using he i
  intro he j
  by_cases hj : j = i
  · subst j; simpa
  simp [hj]

theorem Match.rows (h : Match Z Y) (a : ∀ v i, A v i) (v : V) (x x' : ∀ i, A v i) :
    Z v x = Z v x' ↔ ∀ i, cell a Z v i (x i) = cell a Z v i (x' i) := by
  simp only [h.freeze a,h.single a]

omit [DecidableEq V] in
theorem Match.cols (h : Match Z Y) (a : ∀ v i, A v i) (i : I) (x x' : ∀ v, A v i) :
    Y i x = Y i x' ↔ ∀ v, cell a Z v i (x v) = cell a Z v i (x' v) :=
  h.swap.freeze (fun i v => a v i) _ _ _

end Freezing

theorem card_kernel {X U T : Type} [Fintype U] [Fintype T] {f : X → U} {g : X → T}
    (hf : Surjective f) (hg : Surjective g) (he : ∀ x y, f x = f y ↔ g x = g y) :
    Fintype.card U = Fintype.card T := by
  choose r hr using hf
  have hi : Injective (g ∘ r) := by
    intro x y h
    exact (hr x).symm.trans (((he _ _).mpr h).trans (hr y))
  have hs : Surjective (g ∘ r) := by
    intro t
    obtain ⟨x,rfl⟩ := hg t
    exact ⟨f x,(he _ _).mp (hr _)⟩
  exact Fintype.card_congr (Equiv.ofBijective _ ⟨hi,hs⟩)


def count {X U : Type} (f : X → U) := Nat.card (Set.range f)

theorem card_split {J : Type} [Fintype J] {D : J → Type} [∀ j, Finite (D j)]
    {X E : Type} [Fintype E] {f : X → E} (g : ∀ j, X → D j) (hf : Surjective f)
    (hg : ∀ a : ∀ j, D j, (∀ j, a j ∈ Set.range (g j)) → ∃ x, ∀ j, g j x = a j)
    (he : ∀ x y, f x = f y ↔ ∀ j, g j x = g j y) :
    Fintype.card E = ∏ j, count (g j) := by
  classical
  let _ (j : J) := Fintype.ofFinite (Set.range (g j))
  let G : X → ∀ j, Set.range (g j) := fun x j => ⟨g j x, x, rfl⟩
  have hs : Surjective G := by
    intro a
    obtain ⟨x,hx⟩ := hg (fun j => a j) (fun j => (a j).property)
    exact ⟨x,funext fun j => Subtype.ext (hx j)⟩
  have eq : ∀ x y, f x = f y ↔ G x = G y := by
    intro x y
    rw [he]
    exact ⟨fun h => funext fun j => Subtype.ext (h j),
      fun h j => congrArg Subtype.val (congrFun h j)⟩
  rw [card_kernel hf hs eq,Fintype.card_pi]
  simp [count,Nat.card_eq_fintype_card]

theorem product_split {J : Type} [Fintype J] {D : J → Type} [∀ j, Finite (D j)]
    {X : J → Type} {E : Type} [Fintype E] {f : (∀ j, X j) → E}
    (base : ∀ j, X j) (g : ∀ j, X j → D j) (hf : Surjective f)
    (he : ∀ x y, f x = f y ↔ ∀ j, g j (x j) = g j (y j)) :
    Fintype.card E = ∏ j, count (g j) := by
  have hr (j) : Set.range (fun x : ∀ j, X j => g j (x j)) = Set.range (g j) := by
    ext t
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨x j,rfl⟩
    rintro ⟨a,rfl⟩
    classical
    exact ⟨update base j a,by simp⟩
  rw [card_split (fun j x => g j (x j)) hf _ he]
  · simp only [count,hr]
  intro a ha
  simp_rw [hr] at ha
  choose x hx using ha
  exact ⟨x,hx⟩


theorem surj_at {J : Type} {X : Type} {D : J → Type}
    {f : X → ∀ j, D j} (x : X) (h : Surjective f) (j) :
    Surjective fun x => f x j := by
  classical
  intro d
  obtain ⟨y,hy⟩ := h (update (f x) j d)
  exact ⟨y,by simp [hy]⟩

/-- The three arrays of link cardinalities factor over a third-order
integer tensor. The source and sink directions are transposes. -/
theorem cartesian [Fintype V] [Fintype I] [Fintype W]
    {X : V → I → Type} {E : V → W → Type} {D : W → I → Type}
    [∀ v i, Fintype (X v i)] [∀ v w, Fintype (E v w)] [∀ w i, Fintype (D w i)]
    (a : ∀ v i, X v i)
    (z : ∀ v, (∀ i, X v i) ≃ (∀ w, E v w))
    (y : ∀ i, (∀ v, X v i) ≃ (∀ w, D w i))
    (h : ∀ w, Match (A:=X) (fun v r => z v r w) (fun i r => y i r w)) :
    ∃ m : V → I → W → ℕ,
      (∀ v i, Fintype.card (X v i) = ∏ w, m v i w) ∧
      (∀ v w, Fintype.card (E v w) = ∏ i, m v i w) ∧
      (∀ w i, Fintype.card (D w i) = ∏ v, m v i w) := by
  classical
  let g := fun v i w => cell a (fun v r => z v r w) v i
  have e (v w) (u u') : z v u w = z v u' w ↔
      ∀ i, g v i w (u i) = g v i w (u' i) := (h w).rows a v u u'
  refine ⟨fun v i w => count (g v i w), ?_,?_,?_⟩
  · intro v i
    refine card_split (f:=id) (g v i) surjective_id ?_ ?_
    · intro b hb
      choose t ht using hb
      obtain ⟨u,hu⟩ := (z v).surjective b
      refine ⟨u i,fun w => ?_⟩
      have h' : z v u w = z v (update (a v) i (t w)) w := (congrFun hu w).trans (ht w).symm
      have hh := (e _ _ _ _).mp h' i
      rw [update_self] at hh
      exact hh.trans (ht w)
    intro t u
    refine ⟨fun eq w => congrArg _ eq,fun ht => ?_⟩
    have hu : update (a v) i t = update (a v) i u := (z v).injective (funext ht)
    simpa using congrFun hu i
  · exact fun v w => product_split (a v) (fun i => g v i w)
      (surj_at (a v) (z v).surjective w) (e v w)
  exact fun w i => product_split (fun v => a v i) (fun v => g v i w)
    (surj_at (fun v => a v i) (y i).surjective w) ((h w).cols a i)

end
end FullCuts
