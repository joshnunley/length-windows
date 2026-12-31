import Flow.Order
import Flow.Families
import Flow.Concat
import Flow.Routing

/-! The results in the order of the paper, for arbitrary fixed schedules on simple graphs.

`Realizes S n w` says that the lengths satisfying `S` are the feasible lengths of a network
in the unit class with at most `n` vertices and pathwidth at most `w`. The network has a
common positive demand that is maximum, also on the closed rate region, its graph is simple,
connected and bipartite with diameter at most six, and nonterminal degrees are at most six. -/

namespace FullCuts
open Finset Function
noncomputable section
open scoped Classical

variable {A X : Type}

/-! ### Theorem 1 -/

/-- Theorem 1. A formula with `c` clauses and `r` designated variables gives the lengths
zero, `2 ^ r + i` for the inputs `i` that extend to a satisfying assignment, and all lengths
from `2 * 2 ^ r` on. -/
theorem boolean_windows (f : Formula A) (t : List A) :
    Realizes (InputWindow f t (2 ^ t.length) (2 * 2 ^ t.length))
      (66 * (28 * f.length + 14 * t.length + 25) + 6)
      (66 * (28 * f.length + 14 * t.length + 25) + 6) :=
  window_graph f t

/-! ### Theorem 2 -/

section Decisions
variable {V W : Type} [Fintype V] [Fintype W] {L : Layers V Hue W}

/-- The lengths of the network on the layered data `L`. -/
def Lengths (L : Layers V Hue W) (m : ℕ) : Prop :=
  Feasible (unitCap L.graph) (srcAt V W) (dstAt V W) L.d m

theorem lengths_grid (hu : Wiring.Unit L) (hl : Balanced L) (m : ℕ) : Lengths L m ↔ Grid L m := by
  rw [Lengths,unit_graph hu,feasible_iff_grid hl]

theorem lengths_achieves (hu : Wiring.Unit L) (hl : Balanced L) (m : ℕ) :
    Lengths L m ↔ Achieves L m := by
  rw [lengths_grid hu hl,exact_protocol_iff hl]

/-- Membership has a table with entries at most `m` as a certificate. -/
theorem membership_certificate (hu : Wiring.Unit L) (hl : Balanced L) (m : ℕ) :
    Lengths L m ↔ ∃ a : V → Hue → W → ℕ, (∀ v i w, a v i w ≤ m) ∧
      (∀ v i, ∑ w, a v i w = m * L.R v i) ∧ (∀ v w, ∑ i, a v i w = m * L.M v w) ∧
      ∀ w i, ∑ v, a v i w = m * L.C w i := by
  rw [lengths_grid hu hl]
  constructor
  · rintro ⟨a,h₁,h₂,h₃⟩
    refine ⟨a,fun v i w => ?_,h₁,h₂,h₃⟩
    calc a v i w ≤ ∑ w, a v i w := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ w)
      _ = m * L.R v i := h₁ v i
      _ ≤ m * 1 := Nat.mul_le_mul_left _ (hu.1 v i)
      _ = m := mul_one m
  rintro ⟨a,-,h⟩
  exact ⟨a,h⟩

/-- A tail is contained in the spectrum when its first `B` lengths are. -/
theorem tail_certificate (hu : Wiring.Unit L) (hl : Balanced L) {B : ℕ} (hB : 0 < B) :
    (∀ m, B ≤ m → Lengths L m) ↔ ∀ m, B ≤ m → m < 2 * B → Lengths L m := by
  simp only [lengths_achieves hu hl]
  exact tail_test hl hB

theorem lengths_split (hu : Wiring.Unit L) (hl : Balanced L) (P : AddSubmonoid ℕ) :
    (∀ m, Lengths L m → m ∈ P) ↔
      ∀ m ≤ atomLimit (Fintype.card V), Lengths L m → m ∈ P := by
  refine ⟨fun h m _ => h m,fun h m => ?_⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hb : m ≤ atomLimit (Fintype.card V)
    · exact h m hb hm
    obtain ⟨a,b,rfl,ha,hb,h₁,h₂⟩ := split_length hu hl ((lengths_achieves hu hl _).mp hm)
      (not_le.mp hb)
    exact P.add_mem (ih a (by omega) ((lengths_achieves hu hl _).mpr h₁))
      (ih b (by omega) ((lengths_achieves hu hl _).mpr h₂))

/-- Containment in the spectrum of any network with separate terminals needs only the
lengths up to `(9v + 1) * 4 ^ (9v + 1)`, where `v` is the size of the first relay layer. -/
theorem containment_certificate (hu : Wiring.Unit L) (hl : Balanced L) {Y I : Type}
    (c : Y → Y → ℕ) (s t : I → Y) (d : I → ℕ) (hst : ∀ i j, s j ≠ t i) :
    (∀ m, Lengths L m → Feasible c s t d m) ↔
      ∀ m ≤ (9 * Fintype.card V + 1) * 4 ^ (9 * Fintype.card V + 1),
        Lengths L m → Feasible c s t d m :=
  lengths_split hu hl (spectrum c s t d hst)

end Decisions

/-- Theorem 2(i), hardness. At any fixed length `B` the network decides satisfiability, and
only two spectra occur. -/
theorem single_length (f : Formula A) {B : ℕ} (hB : 0 < B) :
    ∃ S, Realizes S (satCost f [] B (B+1)) (satCost f [] B (B+1)) ∧
      (S B ↔ ∃ y, Satisfies f y) ∧
      ((∀ m, S m ↔ m = 0 ∨ B ≤ m) ∨ ∀ m, S m ↔ m = 0 ∨ B + 1 ≤ m) := by
  refine ⟨_,exception_graph f hB,?_,?_⟩
  · constructor
    · rintro (h | h | h)
      · omega
      · omega
      exact h.2
    exact fun h => Or.inr (Or.inr ⟨rfl,h⟩)
  by_cases h : ∃ y, Satisfies f y
  · left
    intro m
    simp only [h,and_true]
    omega
  right
  intro m
  simp only [h,and_false,or_false]
  omega

/-- The comparison network for containment and equality, at pathwidth at most 535. -/
theorem comparison {B : ℕ} (hB : 0 < B) :
    Realizes (fun m => m = 0 ∨ B ≤ m) (narrowCost 0 0 B B) 535 := by
  have h := narrow_shift ([] : Formula Empty) [] [] List.nodup_nil (by simp) (B:=B) (R:=B)
    (by simpa using Nat.succ_le_of_lt hB) hB (by omega)
  refine h.iff fun m => ?_
  rw [satWindow_iff]
  have e : keep (· ∈ ([] : List Empty)) [] = [] := rfl
  constructor
  · rintro (h | h | ⟨x,h,-⟩)
    · exact Or.inl h
    · exact Or.inr h
    exact Or.inr (h ▸ Nat.le_add_right _ _)
  exact fun h => h.imp id Or.inl

/-- What a network with the lengths `InputWindow f t B (B + 2 ^ r)` answers about the
formula: single inputs, the universal-existential question as a tail, as a containment and as
an equality of spectra, and the numbers of inputs with and without a satisfying extension. -/
structure Answers (f : Formula A) (t : List A) (B : ℕ) (S : ℕ → Prop) : Prop where
  zero : S 0
  below : ∀ m, 0 < m → m < B → ¬ S m
  above : ∀ m, B + 2 ^ t.length ≤ m → S m
  input : ∀ x : A → Bool, S (B + readBits x t) ↔ Extends f t x
  tail : (∀ m, B ≤ m → S m) ↔ ∀ x, Extends f t x
  contained : (∀ m, m = 0 ∨ B ≤ m → S m) ↔ ∀ x, Extends f t x
  equal : (∀ m, S m ↔ m = 0 ∨ B ≤ m) ↔ ∀ x, Extends f t x
  count : ((Ico B (B + 2 ^ t.length)).filter S).card =
    (univ.filter fun x : Fin t.length → Bool =>
      ∃ y, Satisfies f y ∧ ∀ i, x i = y (t.get i)).card
  missing : ((Ico B (B + 2 ^ t.length)).filter fun m => ¬ S m).card =
    (univ.filter fun x : Fin t.length → Bool =>
      ¬ ∃ y, Satisfies f y ∧ ∀ i, x i = y (t.get i)).card

theorem inputWindow_answers (f : Formula A) {t : List A} (ht : t.Nodup) {B : ℕ} (hB : 0 < B) :
    Answers f t B (InputWindow f t B (B + 2 ^ t.length)) := by
  have low : ∀ m, InputWindow f t B (B + 2 ^ t.length) m → m = 0 ∨ B ≤ m := by
    have : 0 < 2 ^ t.length := by positivity
    rintro m (h | h | ⟨x,h,-⟩) <;> omega
  have tail := inputWindow_tail f ht hB
  have cont : (∀ m, m = 0 ∨ B ≤ m → InputWindow f t B (B + 2 ^ t.length) m) ↔
      ∀ x, Extends f t x := by
    rw [← tail]
    refine ⟨fun h m hm => h m (Or.inr hm),?_⟩
    rintro h m (rfl | hm)
    · exact Or.inl rfl
    exact h m hm
  refine ⟨Or.inl rfl,fun m h₀ h₁ h => ?_,fun m h => Or.inr (Or.inl h),
    inputWindow_at f t hB,tail,cont,?_,inputWindow_count f ht hB,inputWindow_missing f ht hB⟩
  · have := low m h
    omega
  rw [← cont]
  exact ⟨fun h m => (h m).mpr,fun h m => ⟨low m,h m⟩⟩

/-- Theorem 2(ii) and (iv), hardness, with the networks of Theorem 1. -/
theorem window_answers (f : Formula A) {t : List A} (ht : t.Nodup) :
    ∃ S, Realizes S (66 * (28 * f.length + 14 * t.length + 25) + 6)
        (66 * (28 * f.length + 14 * t.length + 25) + 6) ∧
      Answers f t (2 ^ t.length) S := by
  have h := boolean_windows f t
  rw [two_mul] at h
  exact ⟨_,h,inputWindow_answers f ht (by positivity)⟩

/-- Theorem 2, last sentence. The same questions at pathwidth at most 535, with at most
`4818 (c + 1) (h + 1)` vertices for a number `h ≤ r + 3c` of variables. -/
theorem narrow_answers (f : Formula A) {t : List A} (ht : t.Nodup) :
    ∃ h S, t.length ≤ h ∧ h ≤ t.length + 3 * f.length ∧
      Realizes S (4818 * ((f.length + 1) * (h + 1))) 535 ∧ Answers f t (2 ^ h) S := by
  obtain ⟨h,h₁,h₂,hr⟩ := narrow_window_all f ht
  exact ⟨h,_,h₁,h₂,hr,inputWindow_answers f ht (by positivity)⟩

/-- Membership at bounded pathwidth: one length decides satisfiability. -/
theorem narrow_single (f : Formula A) :
    ∃ h S, h ≤ 3 * f.length ∧ Realizes S (4818 * ((f.length + 1) * (h + 1))) 535 ∧
      (S (2 ^ h) ↔ ∃ y, Satisfies f y) := by
  obtain ⟨h,-,h₂,hr⟩ := narrow_window_all f (t:=[]) List.nodup_nil
  exact ⟨h,_,by simpa using h₂,hr,inputWindow_single f (by positivity)⟩

/-! ### Theorem 4 -/

/-- Theorem 4. For balanced capacities and any fixed schedule, a length is feasible exactly
when the table exists, and exactly when a bit routing in three rounds exists. -/
theorem three_cuts {V I W : Type} [Fintype V] [Fintype I] [Fintype W] {L : Layers V I W}
    (hl : Balanced L) (m : ℕ) :
    (Feasible L.cap (srcAt V W) (dstAt V W) L.d m ↔ Grid L m) ∧
      (Feasible L.cap (srcAt V W) (dstAt V W) L.d m ↔ Routes L m) :=
  ⟨feasible_iff_grid hl m,(feasible_iff_grid hl m).trans (routes_iff hl m).symm⟩

/-! ### Proposition 7 -/

/-- Proposition 7. -/
theorem shift_and_tail (f : Formula A) (t : List A) {B R : ℕ} (hB : 0 < B) (hR : 0 < R)
    (hBR : R ≤ 2 * B) :
    Realizes (InputWindow f t B R)
      (66 * (28 * f.length + 6 * t.length + cost B + cost R + 17) + 6)
      (66 * (28 * f.length + 6 * t.length + cost B + cost R + 17) + 6) :=
  (shift_graph f t hB hR hBR).iff fun m => satWindow_iff f t B R m

/-! ### Proposition 8 -/

/-- Proposition 8, with `H = 4 ^ (9v + 1)` and `A = (9v + 1) H` for `v` vertices in the first
relay layer. -/
theorem atoms {V W : Type} [Fintype V] [Fintype W] {L : Layers V Hue W}
    (hu : Wiring.Unit L) (hl : Balanced L) :
    ((∃ m, 0 < m ∧ Lengths L m) → ∃ a, 0 < a ∧ a ≤ 4 ^ (9 * Fintype.card V + 1) ∧
      Lengths L a ∧ ∀ m, 4 ^ (9 * Fintype.card V + 1) *
        ((9 * Fintype.card V + 1) * 4 ^ (9 * Fintype.card V + 1)) ≤ m →
          (Lengths L m ↔ Lengths L (m + a))) ∧
    (∀ m, Lengths L m → (∀ a b, 0 < a → 0 < b → Lengths L a → Lengths L b → m ≠ a + b) →
      m ≤ (9 * Fintype.card V + 1) * 4 ^ (9 * Fintype.card V + 1)) ∧
    ∀ P : AddSubmonoid ℕ, (∀ m, Lengths L m → m ∈ P) ↔
      ∀ m ≤ (9 * Fintype.card V + 1) * 4 ^ (9 * Fintype.card V + 1), Lengths L m → m ∈ P := by
  refine ⟨?_,fun m hm h => ?_,lengths_split hu hl⟩
  · rintro ⟨m,h₀,hm⟩
    simp only [lengths_achieves hu hl] at hm ⊢
    obtain ⟨a,h₁,h₂,h₃,h₄⟩ := regularity hu hl hm h₀
    exact ⟨a,h₁,h₂,h₃,h₄⟩
  by_contra hb
  obtain ⟨a,b,e,ha,hb,h₁,h₂⟩ := split_length hu hl ((lengths_achieves hu hl _).mp hm)
    (not_le.mp hb)
  exact h a b ha hb ((lengths_achieves hu hl _).mpr h₁) ((lengths_achieves hu hl _).mpr h₂) e

end
end FullCuts
