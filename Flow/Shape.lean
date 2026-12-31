import Flow.Embed
import Flow.Clauses

/-! Graph-theoretic shape of the layered networks with unit capacities. -/

namespace FullCuts
open Finset Function
noncomputable section
open scoped Classical

/-- A path decomposition of width at most `w`, written as a list of bags. -/
def PathwidthLE {X : Type} (G : SimpleGraph X) (w : ℕ) : Prop :=
  ∃ (n : ℕ) (bag : Fin n → Finset X), (∀ v, ∃ i, v ∈ bag i) ∧
    (∀ u v, G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i) ∧
    (∀ i j k, i ≤ j → j ≤ k → ∀ v, v ∈ bag i → v ∈ bag k → v ∈ bag j) ∧
    ∀ i, (bag i).card ≤ w + 1

theorem PathwidthLE.mono {X : Type} {G : SimpleGraph X} {w w' : ℕ} (h : PathwidthLE G w)
    (hw : w ≤ w') : PathwidthLE G w' := by
  obtain ⟨n,bag,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨n,bag,h₁,h₂,h₃,fun i => (h₄ i).trans (by omega)⟩

variable {V I W : Type}

/-- The simple graph of a layered network, with one edge for each positive capacity. -/
def Layers.graph (L : Layers V I W) : SimpleGraph (Site V I W) where
  Adj u v := 0 < L.cap u v
  symm := ⟨fun u v h => by rwa [L.cap_symm]⟩
  loopless := ⟨fun u h => by rcases u with (u|u)|(u|u) <;> exact absurd h (lt_irrefl 0)⟩

theorem Layers.graph_adj (L : Layers V I W) (u v) : L.graph.Adj u v ↔ 0 < L.cap u v := Iff.rfl

theorem unit_graph {L : Layers V Hue W} (hu : Wiring.Unit L) : unitCap L.graph = L.cap := by
  funext u v
  have h : L.cap u v ≤ 1 := by
    rcases u with (u|u)|(u|u) <;> rcases v with (v|v)|(v|v) <;>
      first | exact Nat.zero_le _ | exact hu.1 _ _ | exact hu.2.1 _ _ | exact hu.2.2 _ _
  unfold unitCap
  rw [L.graph_adj]
  split <;> omega

theorem bipartite (L : Layers V I W) : L.graph.Colorable 2 := by
  let f : Site V I W → Bool
    | .inl (.inl _) => false
    | .inl (.inr _) => true
    | .inr (.inl _) => true
    | .inr (.inr _) => false
  refine ⟨SimpleGraph.Coloring.mk (fun u => if f u then 1 else 0) ?_⟩
  intro u v h
  rw [L.graph_adj] at h
  rcases u with (u|u)|(u|u) <;> rcases v with (v|v)|(v|v) <;>
    first | exact absurd h (lt_irrefl 0) | simp [f]

variable [Fintype V] [Fintype I] [Fintype W]

theorem unit_degree {X : Type} [Fintype X] (G : SimpleGraph X) (u : X) :
    ∑ v, unitCap G u v = G.degree u := by
  simp only [unitCap]
  rw [← card_filter,← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp

theorem sum_site (f : Site V I W → ℕ) :
    ∑ u, f u = (∑ i, f (srcAt V W i) + ∑ i, f (dstAt V W i)) +
      (∑ v, f (rowAt I W v) + ∑ w, f (colAt V I w)) := by
  simp only [Fintype.sum_sum_type]

section Hues
variable {L : Layers V Hue W}

theorem degree_row (hu : Wiring.Unit L) (hl : Balanced L) (v : V) :
    L.graph.degree (rowAt Hue W v) = 2 * ∑ i, L.R v i := by
  rw [← unit_degree,unit_graph hu,sum_site]
  have := hl.2.1 v
  simp only [Layers.cap,sum_const_zero]
  omega

theorem degree_col (hu : Wiring.Unit L) (hl : Balanced L) (w : W) :
    L.graph.degree (colAt V Hue w) = 2 * ∑ i, L.C w i := by
  rw [← unit_degree,unit_graph hu,sum_site]
  have := hl.2.2.1 w
  simp only [Layers.cap,sum_const_zero]
  omega

theorem degree_src (hu : Wiring.Unit L) (hl : Balanced L) (i : Hue) :
    L.graph.degree (srcAt V W i) = L.d i := by
  rw [← unit_degree,unit_graph hu,sum_site]
  have := hl.1 i
  simp only [Layers.cap,sum_const_zero]
  omega

theorem degree_dst (hu : Wiring.Unit L) (hl : Balanced L) (i : Hue) :
    L.graph.degree (dstAt V W i) = L.d i := by
  rw [← unit_degree,unit_graph hu,sum_site]
  have := hl.2.2.2 i
  simp only [Layers.cap,sum_const_zero]
  omega

theorem hue_sum_le (f : Hue → ℕ) (hf : ∀ i, f i ≤ 1) : ∑ i, f i ≤ 3 :=
  (sum_le_sum (s:=univ) (fun i _ => hf i)).trans (by simp [Hue])

/-- Every relay has degree at most six. -/
theorem degree_le (hu : Wiring.Unit L) (hl : Balanced L) (x : V ⊕ W) :
    L.graph.degree (.inr x : Site V Hue W) ≤ 6 := by
  rcases x with v|w
  · have h := degree_row hu hl v
    have := hue_sum_le _ (hu.1 v)
    change L.graph.degree (rowAt Hue W v) ≤ 6
    omega
  have h := degree_col hu hl w
  have := hue_sum_le _ (hu.2.2 w)
  change L.graph.degree (colAt V Hue w) ≤ 6
  omega

/-- The number of edges is three times the total demand. -/
theorem card_edges (hu : Wiring.Unit L) (hl : Balanced L) :
    L.graph.edgeFinset.card = 3 * ∑ i, L.d i := by
  have h := L.graph.sum_degrees_eq_twice_card_edges
  rw [sum_site] at h
  simp only [degree_src hu hl,degree_dst hu hl,degree_row hu hl,degree_col hu hl,← mul_sum] at h
  have h₁ : ∑ v, ∑ i, L.R v i = ∑ i, L.d i := by rw [sum_comm]; simp only [hl.1]
  have h₂ : ∑ w, ∑ i, L.C w i = ∑ i, L.d i := by rw [sum_comm]; simp only [hl.2.2.2]
  rw [h₁,h₂] at h
  omega

/-- A common demand feasible at any positive length is at most the average cut. -/
theorem common_max (hu : Wiring.Unit L) (hl : Balanced L) {k d m : ℕ} (hd : ∀ i, L.d i = k)
    (hm : 0 < m) (h : Feasible (unitCap L.graph) (srcAt V W) (dstAt V W) (fun _ => d) m) :
    d ≤ k := by
  have := h.source_bound hm 0 (by simp)
  rwa [unit_degree,degree_src hu hl,hd] at this

/-- The same bound for the closure of the zero-error rate region. -/
theorem common_rate_max (hu : Wiring.Unit L) (hl : Balanced L) {k : ℕ} (hd : ∀ i, L.d i = k)
    {x : ℝ} (h : (fun _ => x) ∈ closure (RateRegion (unitCap L.graph) (srcAt V W) (dstAt V W))) :
    x ≤ k := by
  have := closure_cut h {srcAt V W 0} {0} (by simp) (by simp)
  simp only [sum_singleton] at this
  refine this.trans ?_
  have h' := degree_src hu hl 0
  rw [← unit_degree,hd] at h'
  rw [← h']
  exact_mod_cast sum_le_sum_of_subset (subset_univ _)

theorem near_source (hr : ∀ v i, L.R v i = 1) (hc : ∀ w, 0 < ∑ v, L.M v w)
    (ht : ∀ i, 0 < ∑ w, L.C w i) (hs : Nonempty V) (x : Site V Hue W) :
    ∃ p : L.graph.Walk (srcAt V W 0) x, p.length ≤ 3 := by
  have h₁ (v : V) (i : Hue) : L.graph.Adj (srcAt V W i) (rowAt Hue W v) := by
    rw [L.graph_adj]; change 0 < L.R v i; rw [hr]; decide
  have h₂ (w : W) : ∃ p : L.graph.Walk (srcAt V W 0) (colAt V Hue w), p.length = 2 := by
    obtain ⟨v,-,hv⟩ := exists_ne_zero_of_sum_ne_zero (hc w).ne'
    have h : L.graph.Adj (rowAt Hue W v) (colAt V Hue w) := Nat.pos_of_ne_zero hv
    exact ⟨.cons (h₁ v 0) (.cons h .nil),rfl⟩
  rcases x with (i|i)|(v|w)
  · obtain ⟨v⟩ := hs
    exact ⟨.cons (h₁ v 0) (.cons (h₁ v i).symm .nil),by simp⟩
  · obtain ⟨w,-,hw⟩ := exists_ne_zero_of_sum_ne_zero (ht i).ne'
    obtain ⟨p,hp⟩ := h₂ w
    have h : L.graph.Adj (colAt V Hue w) (dstAt V W i) := Nat.pos_of_ne_zero hw
    exact ⟨p.append (.cons h .nil),by simp [hp]⟩
  · exact ⟨.cons (h₁ v 0) .nil,by simp⟩
  obtain ⟨p,hp⟩ := h₂ w
  exact ⟨p,by omega⟩

end Hues

/-- The structural restrictions stated in Theorem 1, for a simple graph with three pairs
at common demand `d`. The last two fields say that `d` is the maximum common rate. -/
structure Shape {X : Type} [Fintype X] (G : SimpleGraph X) (s t : Hue → X) (d : ℕ) : Prop where
  distinct : Injective (Sum.elim s t)
  bipartite : G.Colorable 2
  connected : G.Connected
  diameter : ∀ u v, G.dist u v ≤ 6
  degree : ∀ v, (∀ i, v ≠ s i) → (∀ i, v ≠ t i) → G.degree v ≤ 6
  positive : 0 < d
  maximum : ∀ m d', 0 < m → Feasible (unitCap G) s t (fun _ => d') m → d' ≤ d
  rate : ∀ x : ℝ, (fun _ => x) ∈ closure (RateRegion (unitCap G) s t) → x ≤ d

theorem layered_shape {L : Layers V Hue W} (hu : Wiring.Unit L) (hl : Balanced L) {k : ℕ}
    (hd : ∀ i, L.d i = k) (hk : 0 < k) (hr : ∀ v i, L.R v i = 1) (hc : ∀ w, 0 < ∑ v, L.M v w) :
    Shape L.graph (srcAt V W) (dstAt V W) k := by
  have hs : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hl.1 0
    rw [hd] at this
    simp at this
    omega
  have near := near_source hr hc (fun i => by rw [hl.2.2.2,hd]; exact hk) hs
  have hconn : L.graph.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨srcAt V W 0,fun x => (near x).elim fun p _ => ⟨p⟩⟩
  refine ⟨?_,bipartite L,hconn,fun u v => ?_,?_,hk,fun m d' hm h => common_max hu hl hd hm h,
    fun x h => common_rate_max hu hl hd h⟩
  · rintro (i|i) (j|j) h
    · simpa using h
    · simp at h
    · simp at h
    simpa using h
  · obtain ⟨p,hp⟩ := near u
    obtain ⟨q,hq⟩ := near v
    have := SimpleGraph.dist_le (p.reverse.append q)
    simp only [SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_reverse] at this
    omega
  rintro ((i|i)|x) h₁ h₂
  · exact absurd rfl (h₁ i)
  · exact absurd rfl (h₂ i)
  exact degree_le hu hl x

end
end FullCuts
