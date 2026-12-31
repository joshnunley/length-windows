import Flow.Network
import Flow.Protocol

/-! The layered data as an undirected network. Arbitrary fixed schedules on that network
are feasible at exactly the lengths of the layered protocols. -/

namespace FullCuts
open Finset Function
noncomputable section
open scoped Classical

variable {V I W : Type}

/-- Vertices: sources, sinks, first relay layer, second relay layer. -/
abbrev Site (V I W : Type) := (I ⊕ I) ⊕ (V ⊕ W)

abbrev srcAt (V W : Type) {I : Type} (i : I) : Site V I W := .inl (.inl i)
abbrev dstAt (V W : Type) {I : Type} (i : I) : Site V I W := .inl (.inr i)
abbrev rowAt (I W : Type) {V : Type} (v : V) : Site V I W := .inr (.inl v)
abbrev colAt (V I : Type) {W : Type} (w : W) : Site V I W := .inr (.inr w)

/-- The symmetric capacities of the layered network. Every other pair has capacity zero. -/
def Layers.cap (L : Layers V I W) : Site V I W → Site V I W → ℕ
  | .inl (.inl i), .inr (.inl v) => L.R v i
  | .inr (.inl v), .inl (.inl i) => L.R v i
  | .inr (.inl v), .inr (.inr w) => L.M v w
  | .inr (.inr w), .inr (.inl v) => L.M v w
  | .inr (.inr w), .inl (.inr i) => L.C w i
  | .inl (.inr i), .inr (.inr w) => L.C w i
  | _, _ => 0

theorem Layers.cap_symm (L : Layers V I W) (u v) : L.cap u v = L.cap v u := by
  rcases u with (u|u)|(u|u) <;> rcases v with (v|v)|(v|v) <;> rfl

section Tapes
variable {X : Type} {P : I → Type} {s t : I → X} {n m : ℕ} {c : X → X → ℕ} {A B : Type}

/-- The slots of a protocol that use a prescribed family of directed edges. -/
def Protocol.tape (U : Protocol P s t n) (e : A → B → X × X) : Tape (∀ i, P i) A B n where
  size a b j := if U.src j = (e a b).1 ∧ U.dst j = (e a b).2 then U.size j else 1
  run p a b j := ⟨if U.src j = (e a b).1 ∧ U.dst j = (e a b).2 then (U.run p j).val else 0,by
    split <;> simp⟩

theorem Protocol.tape_eq (U : Protocol P s t n) (e : A → B → X × X) (p q a b j) :
    (U.tape e).run p a b j = (U.tape e).run q a b j ↔
      (U.src j = (e a b).1 ∧ U.dst j = (e a b).2 → U.run p j = U.run q j) := by
  rw [Fin.ext_iff]
  by_cases h : U.src j = (e a b).1 ∧ U.dst j = (e a b).2
  · simp [Protocol.tape,h,Fin.ext_iff]
  simp [Protocol.tape,h]

theorem Protocol.quiet {U : Protocol P s t n} (hU : U.Fits c m) (p q : ∀ i, P i) (j)
    (h : c (U.src j) (U.dst j) = 0) : U.run p j = U.run q j := by
  have hb := hU (U.src j) (U.dst j)
  rw [h,mul_zero,pow_zero] at hb
  have hj : j ∈ U.uses (U.src j) (U.dst j) := by simp [Protocol.uses]
  have hs : U.size j ≤ 1 :=
    (single_le_prod (f:=U.size) (fun a _ => Fin.pos (U.run p a)) hj).trans hb
  have h₁ := (U.run p j).isLt
  have h₂ := (U.run q j).isLt
  exact Fin.ext (by omega)

theorem Protocol.tape_costs {U : Protocol P s t n} (hU : U.Fits c m)
    (e : A → B → X × X) (hn : ∀ a b, (e a b).1 ≠ (e a b).2) :
    Costs (U.tape e) (U.tape fun a b => (e a b).swap)
      (fun a b => c (e a b).1 (e a b).2) m := by
  intro a b
  unfold Tape.Letters
  rw [Fintype.card_pi,Fintype.card_pi]
  simp only [Fintype.card_fin]
  simp only [Protocol.tape,Prod.fst_swap,Prod.snd_swap]
  refine le_trans (le_of_eq ?_) (hU (e a b).1 (e a b).2)
  rw [← prod_filter,← prod_filter,← prod_union]
  · refine prod_congr ?_ fun _ _ => rfl
    ext j
    simp [Protocol.uses]
  rw [disjoint_left]
  intro j hj hj'
  simp only [mem_filter,mem_univ,true_and] at hj hj'
  exact hn a b (hj.1.symm.trans hj'.1)

end Tapes

variable {L : Layers V I W} {m : ℕ}

theorem Feasible.achieves (h : Feasible L.cap (srcAt V W) (dstAt V W) L.d m) :
    Achieves L m := by
  obtain ⟨n,U,hU⟩ := h
  let ex : V → I → Site V I W × Site V I W := fun v i => (srcAt V W i,rowAt I W v)
  let ez : V → W → Site V I W × Site V I W := fun v w => (rowAt I W v,colAt V I w)
  let ey : W → I → Site V I W × Site V I W := fun w i => (colAt V I w,dstAt V W i)
  refine ⟨n,⟨U.tape ex,U.tape fun v i => (ex v i).swap,U.tape ez,
    U.tape fun v w => (ez v w).swap,U.tape ey,U.tape fun w i => (ey w i).swap,
    ?_,?_,?_,?_,?_⟩,U.tape_costs hU ex (by simp [ex]),U.tape_costs hU ez (by simp [ez]),
    U.tape_costs hU ey (by simp [ey])⟩
  · intro p q a i hp hr v
    rw [U.tape_eq]
    rintro ⟨hs,-⟩
    refine U.causal p q a (fun j hj => ?_) fun b hb hd => ?_
    · rw [hs] at hj
      obtain rfl : j = i := by simpa [ex] using hj
      exact hp
    rw [hs] at hd
    rcases hu : U.src b with (u|u)|(u|u)
    · exact U.quiet hU _ _ _ (by rw [hu,hd]; rfl)
    · exact U.quiet hU _ _ _ (by rw [hu,hd]; rfl)
    · exact (U.tape_eq _ _ _ _ _ _).mp (hr u b hb) ⟨hu,hd⟩
    exact U.quiet hU _ _ _ (by rw [hu,hd]; rfl)
  · intro p q a v hx hs
    have key (hv : U.src a = rowAt I W v) : U.run p a = U.run q a := by
      refine U.causal p q a (fun j hj => ?_) fun b hb hd => ?_
      · rw [hv] at hj; simp at hj
      rw [hv] at hd
      rcases hu : U.src b with (u|u)|(u|u)
      · exact (U.tape_eq _ _ _ _ _ _).mp (hx u b hb) ⟨hu,hd⟩
      · exact U.quiet hU _ _ _ (by rw [hu,hd]; rfl)
      · exact U.quiet hU _ _ _ (by rw [hu,hd]; rfl)
      exact (U.tape_eq _ _ _ _ _ _).mp (hs u b hb) ⟨hu,hd⟩
    exact ⟨fun w => (U.tape_eq _ _ _ _ _ _).mpr fun h => key h.1,
      fun i => (U.tape_eq _ _ _ _ _ _).mpr fun h => key h.1⟩
  · intro p q a w hz ht
    have key (hv : U.src a = colAt V I w) : U.run p a = U.run q a := by
      refine U.causal p q a (fun j hj => ?_) fun b hb hd => ?_
      · rw [hv] at hj; simp at hj
      rw [hv] at hd
      rcases hu : U.src b with (u|u)|(u|u)
      · exact U.quiet hU _ _ _ (by rw [hu,hd]; rfl)
      · exact (U.tape_eq _ _ _ _ _ _).mp (ht u b hb) ⟨hu,hd⟩
      · exact (U.tape_eq _ _ _ _ _ _).mp (hz u b hb) ⟨hu,hd⟩
      exact U.quiet hU _ _ _ (by rw [hu,hd]; rfl)
    exact ⟨fun i => (U.tape_eq _ _ _ _ _ _).mpr fun h => key h.1,
      fun v => (U.tape_eq _ _ _ _ _ _).mpr fun h => key h.1⟩
  · intro p q a i hy w
    rw [U.tape_eq]
    rintro ⟨hs,-⟩
    refine U.causal p q a (fun j hj => ?_) fun b hb hd => ?_
    · rw [hs] at hj; simp [ey] at hj
    rw [hs] at hd
    rcases hu : U.src b with (u|u)|(u|u)
    · exact U.quiet hU _ _ _ (by rw [hu,hd]; rfl)
    · exact U.quiet hU _ _ _ (by rw [hu,hd]; rfl)
    · exact U.quiet hU _ _ _ (by rw [hu,hd]; rfl)
    exact (U.tape_eq _ _ _ _ _ _).mp (hy u b hb) ⟨hu,hd⟩
  intro p q i hy
  refine U.dec p q i (fun j hj => by simp at hj) fun b hd => ?_
  rcases hu : U.src b with (u|u)|(u|u)
  · exact U.quiet hU _ _ _ (by rw [hu,hd]; rfl)
  · exact U.quiet hU _ _ _ (by rw [hu,hd]; rfl)
  · exact U.quiet hU _ _ _ (by rw [hu,hd]; rfl)
  exact (U.tape_eq _ _ _ _ _ _).mp (congrFun (hy u) b) ⟨hu,hd⟩

/-- Slots indexed by any finite type with a rank can be put in a single order.
Causality with respect to strictly smaller ranks is enough. -/
theorem serialize {X J T : Type} [Fintype T] {P : J → Type} {s t : J → X} {c : X → X → ℕ} {m : ℕ}
    (rank : T → ℕ) (src dst : T → X) (size : T → ℕ) (run : (∀ i, P i) → ∀ a, Fin (size a))
    (causal : ∀ p q a, (∀ i, s i = src a → p i = q i) →
      (∀ b, rank b < rank a → dst b = src a → run p b = run q b) → run p a = run q a)
    (dec : ∀ p q i, (∀ b, dst b = t i → run p b = run q b) → p i = q i)
    (fits : ∀ u v, ∏ a with (src a = u ∧ dst a = v) ∨ (src a = v ∧ dst a = u), size a ≤
      2 ^ (m * c u v)) : Delivers c s t P m := by
  let e₀ := (Fintype.equivFin T).symm
  let e : Fin (Fintype.card T) ≃ T := (Tuple.sort (rank ∘ e₀)).trans e₀
  have he : Monotone (rank ∘ e) := Tuple.monotone_sort (rank ∘ e₀)
  refine ⟨_,⟨src ∘ e,dst ∘ e,size ∘ e,fun p a => run p (e a),?_,?_⟩,?_⟩
  · intro p q a h₁ h₂
    refine causal p q (e a) h₁ fun b hb hd => ?_
    obtain ⟨b,rfl⟩ := e.surjective b
    exact h₂ b (lt_of_not_ge fun h => not_le.mpr hb (he h)) hd
  · intro p q i _ h
    refine dec p q i fun b hd => ?_
    obtain ⟨b,rfl⟩ := e.surjective b
    exact h b hd
  intro u v
  refine le_trans (le_of_eq ?_) (fits u v)
  rw [Protocol.uses,prod_filter,prod_filter]
  exact e.prod_comp fun a =>
    if (src a = u ∧ dst a = v) ∨ (src a = v ∧ dst a = u) then size a else 1

variable [Fintype V] [Fintype I] [Fintype W]

/-- An integer table gives a protocol with three rounds of bit routing on the network. -/
theorem Grid.feasible (h : Grid L m) (hl : Balanced L) :
    Feasible L.cap (srcAt V W) (dstAt V W) L.d m := by
  obtain ⟨x,z,y,hx,hz,hy,hd⟩ : Feeds (Msg L m) (fun v i => Fin (2^(m * L.R v i)))
      (fun v w => Fin (2^(m * L.M v w))) (fun w i => Fin (2^(m * L.C w i))) :=
    (feeds_iff hl (fun _ => Fintype.card_fin _) (fun _ _ => Fintype.card_fin _)
      (fun _ _ => Fintype.card_fin _) (fun _ _ => Fintype.card_fin _)).mpr h
  let src : (V × I) ⊕ (V × W) ⊕ (W × I) → Site V I W
    | .inl a => srcAt V W a.2
    | .inr (.inl a) => rowAt I W a.1
    | .inr (.inr a) => colAt V I a.1
  let dst : (V × I) ⊕ (V × W) ⊕ (W × I) → Site V I W
    | .inl a => rowAt I W a.1
    | .inr (.inl a) => colAt V I a.2
    | .inr (.inr a) => dstAt V W a.2
  let rank : (V × I) ⊕ (V × W) ⊕ (W × I) → ℕ
    | .inl _ => 0
    | .inr (.inl _) => 1
    | .inr (.inr _) => 2
  refine serialize rank src dst (fun a => 2 ^ (m * L.cap (src a) (dst a)))
    (fun p a => match a with
      | .inl a => x p a.1 a.2
      | .inr (.inl a) => z p a.1 a.2
      | .inr (.inr a) => y p a.1 a.2) ?_ ?_ ?_
  · rintro p q (⟨v,i⟩|⟨v,w⟩|⟨w,i⟩) h₁ h₂
    · exact hx p q i (h₁ i rfl) v
    · exact hz p q v (fun i => h₂ (.inl (v,i)) (by simp [rank]) rfl) w
    exact hy p q w (fun v => h₂ (.inr (.inl (v,w))) (by simp [rank]) rfl) i
  · intro p q i h₁
    exact hd p q i fun w => h₁ (.inr (.inr (w,i))) rfl
  intro u v
  by_cases h : ∃ a, (src a = u ∧ dst a = v) ∨ (src a = v ∧ dst a = u)
  · obtain ⟨a,ha⟩ := h
    refine le_trans (le_of_eq (prod_congr (s₂:={a}) ?_ fun _ _ => rfl)) ?_
    · ext b
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      refine ⟨fun hb => ?_,fun hb => hb ▸ ha⟩
      rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases a with ⟨a,a'⟩|⟨a,a'⟩|⟨a,a'⟩ <;>
        rcases b with ⟨b,b'⟩|⟨b,b'⟩|⟨b,b'⟩ <;> simp [src,dst] at hb ⊢ <;> tauto
    rw [prod_singleton]
    rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact le_rfl
    rw [L.cap_symm]
  refine le_trans (le_of_eq (prod_congr (s₂:=∅) ?_ fun _ _ => rfl)) ?_
  · ext a
    simpa using not_or.mp fun ha => h ⟨a,ha⟩
  exact Nat.one_le_two_pow

/-- Theorem 4 for arbitrary schedules on the undirected network. -/
theorem feasible_iff (hl : Balanced L) (m : ℕ) :
    Feasible L.cap (srcAt V W) (dstAt V W) L.d m ↔ Achieves L m :=
  ⟨Feasible.achieves,fun h => (h.grid hl).feasible hl⟩

theorem feasible_iff_grid (hl : Balanced L) (m : ℕ) :
    Feasible L.cap (srcAt V W) (dstAt V W) L.d m ↔ Grid L m :=
  (feasible_iff hl m).trans (exact_protocol_iff hl m)

end
end FullCuts
