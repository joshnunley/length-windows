import Flow.Ordered

/-! Lemmas 5 and 6 for the simple graph of the rotation construction. -/

namespace FullCuts
open Finset Function
noncomputable section
open scoped Classical

variable {X : Type}

/-- The name `x` appears in some equation of the list. -/
def Occurs (s : System X) (x : X) : Prop := ∃ c ∈ s, ∃ i, c.label i = x

/-- At every boundary of the ordered list at most `k` names occur on both sides. -/
def Narrow (s : System X) (k : ℕ) : Prop :=
  ∀ a b, s = a ++ b → ∃ Z : Finset X, Z.card ≤ k ∧ ∀ x, Occurs a x → Occurs b x → x ∈ Z

theorem PathwidthLE.trivial {Y : Type} [Fintype Y] (G : SimpleGraph Y) {n : ℕ}
    (h : Fintype.card Y ≤ n) : PathwidthLE G n :=
  ⟨1,fun _ => univ,fun _ => ⟨0,mem_univ _⟩,fun _ _ _ => ⟨0,mem_univ _,mem_univ _⟩,
    fun _ _ _ _ _ _ _ _ => mem_univ _,fun _ => by rw [card_univ]; omega⟩

/-- A network of the unit class with the structural restrictions of Theorem 1, with at
most `n` vertices and pathwidth at most `w`, whose feasible lengths are exactly `S`. The
network is a simple graph with unit capacities. Feasibility quantifies over all fixed
schedules on that graph. -/
def Realizes (S : ℕ → Prop) (n w : ℕ) : Prop :=
  ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (L : Layers V Hue W) (d : ℕ),
    Wiring.Unit L ∧ Balanced L ∧ (∀ i, L.d i = d) ∧
    Shape L.graph (srcAt V W) (dstAt V W) d ∧
    Fintype.card (Site V Hue W) ≤ n ∧ PathwidthLE L.graph w ∧
    ∀ m, Feasible (unitCap L.graph) (srcAt V W) (dstAt V W) (fun _ => d) m ↔ S m

theorem Realizes.iff {S T : ℕ → Prop} {n w : ℕ} (h : Realizes S n w) (e : ∀ m, S m ↔ T m) :
    Realizes T n w := by
  have he : S = T := funext fun m => propext (e m)
  exact he ▸ h

theorem Realizes.mono {S : ℕ → Prop} {n w n' w' : ℕ} (h : Realizes S n w) (hn : n ≤ n')
    (hw : w ≤ w') : Realizes S n' w' := by
  obtain ⟨V,W,hV,hW,L,d,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  exact ⟨V,W,hV,hW,L,d,h₁,h₂,h₃,h₄,h₅.trans hn,h₆.mono hw,h₇⟩

theorem unit_feasible {V W : Type} [Fintype V] [Fintype W] {L : Layers V Hue W}
    (hu : Wiring.Unit L) (hl : Balanced L) {d : ℕ} (hd : ∀ i, L.d i = d) (m : ℕ) :
    Feasible (unitCap L.graph) (srcAt V W) (dstAt V W) (fun _ => d) m ↔ Achieves L m := by
  rw [unit_graph hu,← feasible_iff hl m,show (fun _ => d) = L.d from funext fun i => (hd i).symm]

variable (s : System X)

/-- A plan whose name cycles follow the order of the equations. -/
theorem make_ordered_plan :
    ∃ F : Plan (Occ s) (Fin s.length), (∀ m, (∃ y, F.Solves m y) ↔ ∃ x, Valid s m x) ∧
      ∀ k, Narrow s k → ∀ j,
        (univ.filter fun h => F.r h ≠ j ∧ F.Spans j h).card ≤ 2 * k := by
  have hsize (j : Fin s.length) :
      (fiber (Sigma.fst : Occ s → _) j).card = 2 ∨
      (fiber (Sigma.fst : Occ s → _) j).card = 3 := by
    rw [counts]; cases s.get j <;> simp [Clause.arity]
  have har (j : Fin s.length) : (s.get j).arity ≤ 3 := by
    cases s.get j <;> simp [Clause.arity]
  let κ : Occ s → ℕ := fun a => 3 * a.1 + a.2
  have hκ : Injective κ := by
    rintro ⟨j,i⟩ ⟨j',i'⟩ h
    have h₁ := i.isLt.trans_le (har j)
    have h₂ := i'.isLt.trans_le (har j')
    simp only [κ] at h
    obtain rfl : j = j' := Fin.ext (by omega)
    obtain rfl : i = i' := Fin.ext (by omega)
    rfl
  obtain ⟨σ,hσ,hf,ho⟩ := ordered_cycles (name s) κ hκ
  obtain ⟨τ,ht,hn⟩ := scramble (Sigma.fst : Occ s → _) fun j => by
    have := hsize j; omega
  have eq (x : X → ℕ) (j : Fin s.length) :
      ∑ p ∈ fiber (Sigma.fst : Occ s → _) j, x (name s p) = (s.get j).run x :=
    (sum_occ j _).trans (Clause.run_eq _ _)
  refine ⟨⟨Sigma.fst,σ,τ,ht,hn,hsize⟩,fun m => ⟨?_,?_⟩,fun k hk j => ?_⟩
  · rintro ⟨y,hy,hs⟩
    obtain ⟨x,hx⟩ := (hσ y).mp hy
    refine ⟨x,(Valid.iff_get _ _ _).mpr fun j => ?_⟩
    rw [← eq]
    exact (sum_congr rfl fun p _ => (hx p).symm).trans (hs j)
  · rintro ⟨x,hx⟩
    exact ⟨fun p => x (name s p),(hσ _).mpr ⟨x,fun _ => rfl⟩,fun j =>
      (eq x j).trans ((Valid.iff_get _ _ _).mp hx j)⟩
  refine Plan.carry_card _ (name s) κ ?_ hκ hf ho ?_ j
  · rintro ⟨j,i⟩ ⟨j',i'⟩ h
    have h₁ := i.isLt.trans_le (har j)
    have h₂ := i'.isLt.trans_le (har j')
    simp only [κ] at h
    exact Fin.le_def.mpr (by dsimp only; omega)
  intro b
  obtain ⟨Z,hZ,h⟩ := hk (s.take b) (s.drop b) (List.take_append_drop b s).symm
  refine ⟨Z,hZ,fun a a' ha hb hb' => h _ ⟨s.get a.1,?_,a.2,rfl⟩ ⟨s.get a'.1,?_,a'.2,ha.symm⟩⟩
  · rw [List.mem_take_iff_getElem]
    exact ⟨a.1,by have := a.1.isLt; dsimp only at hb; omega,rfl⟩
  rw [List.mem_drop_iff_getElem]
  dsimp only at hb'
  refine ⟨a'.1 - b,by have := a'.1.isLt; omega,?_⟩
  simp only [List.get_eq_getElem]
  congr 1
  omega

theorem card_site (V W : Type) [Fintype V] [Fintype W] :
    Fintype.card (Site V Hue W) = 6 + Fintype.card V + Fintype.card W := by
  simp only [Site,Fintype.card_sum,Hue,Fintype.card_fin]
  ring

theorem Plan.quota_total {H J : Type} [Fintype H] [DecidableEq J] (F : Plan H J) (w) :
    ∑ i, F.quota w i = 2 ∨ ∑ i, F.quota w i = 3 := by
  rcases w with p|p|p|p|p
  · exact Or.inl (pair_sum _)
  · exact Or.inl (pair_sum _)
  · exact Or.inl (pair_sum _)
  · exact Or.inl (pair_sum _)
  have h := pick_sum p.2 (F.size p.1)
  exact (F.size p.1).imp h.trans h.trans

theorem Plan.graph_shape {H : Type} [Fintype H] {J : ℕ} (F : Plan H (Fin J))
    (hH : 0 < Fintype.card H) :
    Shape F.network.graph (srcAt _ _) (dstAt _ _) (9 * Fintype.card H) := by
  have hc : Fintype.card (Row H) = 9 * Fintype.card H := by
    simp only [Row,Tag,Hue,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    ring
  refine layered_shape F.unit F.balanced (fun _ => hc) (by omega) (fun _ _ => rfl) fun w => ?_
  rw [F.balanced.2.2.1 w]
  change 0 < ∑ i, F.quota w i
  have := F.quota_total w
  omega

theorem Plan.graph_degree {H : Type} [Fintype H] {J : ℕ} (F : Plan H (Fin J)) (x) :
    F.network.graph.degree (.inr x) = 4 ∨ F.network.graph.degree (.inr x) = 6 := by
  rcases x with v|w
  · right
    refine (degree_row F.unit F.balanced v).trans ?_
    simp [Plan.network,Wiring.net,Hue]
  have h : F.network.graph.degree (colAt _ Hue w) = 2 * ∑ i, F.quota w i :=
    degree_col F.unit F.balanced w
  change F.network.graph.degree (colAt _ Hue w) = 4 ∨ F.network.graph.degree (colAt _ Hue w) = 6
  rw [h]
  have := F.quota_total w
  omega

/-- Lemma 5 and Lemma 6. A nonempty list of `J` equations with `H` occurrences has one
network of the unit class with `21H + 3J + 6` vertices, `81H` edges and common demand `9H`
that works at exactly its feasible lengths. Relays have degree four or six. If at most `k`
names cross each boundary of the list, its pathwidth is at most `71 + 4k`. -/
theorem rotation_graph (hs : 0 < s.length) :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (L : Layers V Hue W),
      Wiring.Unit L ∧ Balanced L ∧ (∀ i, L.d i = 9 * Fintype.card (Occ s)) ∧
      Shape L.graph (srcAt V W) (dstAt V W) (9 * Fintype.card (Occ s)) ∧
      Fintype.card (Site V Hue W) = 21 * Fintype.card (Occ s) + 3 * s.length + 6 ∧
      L.graph.edgeFinset.card = 81 * Fintype.card (Occ s) ∧
      (∀ x, L.graph.degree (.inr x) = 4 ∨ L.graph.degree (.inr x) = 6) ∧
      (∀ k, Narrow s k → PathwidthLE L.graph (71 + 4 * k)) ∧
      ∀ m, Feasible (unitCap L.graph) (srcAt V W) (dstAt V W)
        (fun _ => 9 * Fintype.card (Occ s)) m ↔ ∃ x, Valid s m x := by
  obtain ⟨F,hF,hw⟩ := make_ordered_plan s
  have h₁ : Fintype.card (Row (Occ s)) = 9 * Fintype.card (Occ s) := by
    simp only [Row,Tag,Hue,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    ring
  have h₂ : Fintype.card (Col (Occ s) (Fin s.length)) =
      12 * Fintype.card (Occ s) + 3 * s.length := by
    simp only [Col,Tag,Hue,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    ring
  have h := card_occ s
  refine ⟨_,_,inferInstance,inferInstance,F.network,F.unit,F.balanced,fun _ => h₁,
    F.graph_shape (by omega),?_,?_,F.graph_degree,fun k hk => ?_,fun m => ?_⟩
  · rw [card_site,h₁,h₂]
    ring
  · rw [card_edges F.unit F.balanced]
    have : ∀ i, F.network.d i = 9 * Fintype.card (Occ s) := fun _ => h₁
    simp only [this]
    simp [Hue]
    ring
  · exact (F.pathwidth hs (hw k hk)).mono (by omega)
  exact (unit_feasible F.unit F.balanced (fun _ => h₁) m).trans ((F.achieves_iff m).trans (hF m))

/-- The order bound of Lemma 5 in terms of the number of equations. -/
theorem compile_narrow (hs : 0 < s.length) {k : ℕ} (hk : Narrow s k) :
    Realizes (fun m => ∃ x, Valid s m x) (66 * s.length + 6) (71 + 4 * k) := by
  obtain ⟨V,W,hV,hW,L,h₁,h₂,h₃,h₄,h₅,-,-,h₆,h₇⟩ := rotation_graph s hs
  have h := card_occ s
  exact ⟨V,W,hV,hW,L,_,h₁,h₂,h₃,h₄,by omega,h₆ k hk,h₇⟩

end
end FullCuts
