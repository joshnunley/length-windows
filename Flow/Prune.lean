import Flow.Realized
import Flow.Decisions

/-! Every representation by layered data gives a connected simple graph with the same
lengths. Columns without capacity are removed. Theorem 1 and Proposition 7 follow for
arbitrary fixed schedules on simple graphs. -/

namespace FullCuts
open Finset Function
noncomputable section
open scoped Classical

variable {V W : Type} [Fintype V] [Fintype W]

/-- Columns with a positive margin. -/
abbrev Live (L : Layers V Hue W) := {w : W // 0 < ∑ i, L.C w i}

def Layers.prune (L : Layers V Hue W) : Layers V Hue (Live L) :=
  ⟨L.R,fun v w => L.M v w,fun w i => L.C w i,L.d⟩

omit [Fintype V] in
theorem sum_live (L : Layers V Hue W) (f : W → ℕ)
    (h : ∀ w, ∑ i, L.C w i = 0 → f w = 0) : ∑ w : Live L, f w = ∑ w, f w := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun w => 0 < ∑ i, L.C w i) f]
  refine (Nat.add_zero _).symm.trans (congrArg _ (sum_eq_zero fun w _ => ?_).symm)
  exact h _ (Nat.eq_zero_of_not_pos w.2)

variable {L : Layers V Hue W}

theorem dead_mid (hl : Balanced L) {w} (h : ∑ i, L.C w i = 0) (v) : L.M v w = 0 := by
  rw [← hl.2.2.1 w] at h
  exact sum_eq_zero_iff.mp h v (mem_univ _)

theorem prune_balanced (hl : Balanced L) : Balanced L.prune := by
  refine ⟨hl.1,fun v => (hl.2.1 v).trans ?_,fun w => hl.2.2.1 w,fun i => ?_⟩
  · exact (sum_live L (L.M v) fun w h => dead_mid hl h v).symm
  exact (sum_live L (fun w => L.C w i) fun w h => sum_eq_zero_iff.mp h i (mem_univ _)).trans
    (hl.2.2.2 i)

theorem prune_grid (hl : Balanced L) (m : ℕ) : Grid L.prune m ↔ Grid L m := by
  constructor
  · rintro ⟨a,h₁,h₂,h₃⟩
    let b : V → Hue → W → ℕ := fun v i w => if h : 0 < ∑ i, L.C w i then a v i ⟨w,h⟩ else 0
    have hb (v i) (w : Live L) : b v i w = a v i w := by simp only [b,w.2,dite_true]
    have hd (v i w) (h : ∑ i, L.C w i = 0) : b v i w = 0 := by simp only [b,h,lt_irrefl,dite_false]
    refine ⟨b,fun v i => ?_,fun v w => ?_,fun w i => ?_⟩
    · rw [← sum_live L _ (hd v i)]
      simp only [hb]
      exact h₁ v i
    · by_cases h : 0 < ∑ i, L.C w i
      · have := h₂ v ⟨w,h⟩
        simp only [← hb] at this
        exact this
      have h := Nat.eq_zero_of_not_pos h
      simp only [hd _ _ w h,sum_const_zero,dead_mid hl h,mul_zero]
    by_cases h : 0 < ∑ i, L.C w i
    · have := h₃ ⟨w,h⟩ i
      simp only [← hb] at this
      exact this
    have h := Nat.eq_zero_of_not_pos h
    simp only [hd _ _ w h,sum_const_zero,sum_eq_zero_iff.mp h i (mem_univ _),mul_zero]
  rintro ⟨a,h₁,h₂,h₃⟩
  refine ⟨fun v i w => a v i w,fun v i => ?_,fun v w => h₂ v w,fun w i => h₃ w i⟩
  refine (sum_live L (a v i) fun w h => ?_).trans (h₁ v i)
  have := h₂ v w
  rw [dead_mid hl h,mul_zero] at this
  exact sum_eq_zero_iff.mp this i (mem_univ _)

/-- From layered data to a simple graph with the structural restrictions of Theorem 1. -/
theorem Represents.realizes {S : ℕ → Prop} {b : ℕ} (h : Represents S b) : Realizes S b b := by
  obtain ⟨V,W,hV,hW,L,hu,hl,hp,hd,hr,hb,hs⟩ := h
  have hu' : Wiring.Unit L.prune := ⟨hu.1,fun v w => hu.2.1 v w,fun w i => hu.2.2 w i⟩
  have hl' := prune_balanced hl
  have hR (v i) : L.R v i = 1 := by
    have h := hr v
    have h₀ := hu.1 v 0
    have h₁ := hu.1 v 1
    have h₂ := hu.1 v 2
    rw [Fin.sum_univ_three] at h
    fin_cases i
    · change L.R v 0 = 1; omega
    · change L.R v 1 = 1; omega
    change L.R v 2 = 1; omega
  have hc : Fintype.card (Site V Hue (Live L)) ≤ b := by
    rw [card_site]
    refine le_trans (Nat.add_le_add_left (Fintype.card_le_of_injective (β:=W) Subtype.val
      Subtype.val_injective) _) ?_
    omega
  refine ⟨V,Live L,hV,inferInstance,L.prune,Fintype.card V,hu',hl',hd,
    layered_shape hu' hl' hd hp hR (fun w => ?_),hc,PathwidthLE.trivial _ hc,fun m => ?_⟩
  · rw [hl'.2.2.1 w]
    exact w.2
  rw [unit_feasible hu' hl' hd,exact_protocol_iff hl',prune_grid hl,← exact_protocol_iff hl,hs]

variable {A : Type}

/-- Proposition 7. -/
theorem shift_graph (f : Formula A) (t : List A) {B R : ℕ} (hB : 0 < B) (hR : 0 < R)
    (hBR : R ≤ 2 * B) :
    Realizes (SatWindow f t B R) (66 * (28 * f.length + 6 * t.length + cost B + cost R + 17) + 6)
      (66 * (28 * f.length + 6 * t.length + cost B + cost R + 17) + 6) :=
  (sat_window f t hB hR hBR).realizes

/-- Theorem 1. For a three-term formula `f` and a list `t` of designated variables put
`N = 2 ^ t.length`. The network has at most `66(28c + 14r + 25) + 6` vertices,
and its lengths are zero, the lengths `N + i` for satisfiable inputs `i < N`, and all
lengths from `2N` on. -/
theorem window_graph (f : Formula A) (t : List A) :
    Realizes (fun m => m = 0 ∨ 2 * 2 ^ t.length ≤ m ∨ ∃ x : A → Bool,
        m = 2 ^ t.length + readBits x t ∧ ∃ y, Satisfies f y ∧ ∀ i ∈ t, x i = y i)
      (66 * (28 * f.length + 14 * t.length + 25) + 6)
      (66 * (28 * f.length + 14 * t.length + 25) + 6) := by
  have p := shift_graph f t (B:=2^t.length) (R:=2*2^t.length)
    (by positivity) (by positivity) le_rfl
  have hc : 66 * (28*f.length + 6*t.length + cost (2^t.length) + cost (2*2^t.length) + 17) + 6 =
      66 * (28*f.length + 14*t.length + 25) + 6 := by
    rw [show 2*2^t.length = 2^(t.length+1) by rw [pow_succ,mul_comm]]
    simp only [cost,Nat.log2_eq_log_two,Nat.log_pow (by decide : 1 < 2)]
    ring
  rw [hc] at p
  refine p.iff fun m => ?_
  simp only [SatWindow]
  refine or_congr_right (or_congr_right ⟨?_,?_⟩)
  · rintro ⟨w,hw,h⟩
    exact ⟨w,h,w,hw,fun _ _ => rfl⟩
  rintro ⟨x,h,y,hy,he⟩
  refine ⟨y,hy,h.trans (congrArg (_ + ·) (digits_eq fun a ha => ?_))⟩
  rw [he a ha]

/-- Theorem 3, first sentence: every additive submonoid is a spectrum in the unit class. -/
theorem all_spectra_graph (S : AddSubmonoid ℕ) : ∃ n, Realizes (fun m => m ∈ S) n n := by
  obtain ⟨b,h⟩ := all_spectra S
  exact ⟨b,h.realizes⟩

/-- Theorem 3, multiples of `q`. -/
theorem multiples_graph (q : ℕ) :
    Realizes (fun m => q ∣ m) (264 * q.log2 + 600) (264 * q.log2 + 600) :=
  (multiples q).realizes

/-- The two possible spectra of Theorem 2(i). -/
theorem exception_graph (f : Formula A) {B : ℕ} (hB : 0 < B) :
    Realizes (fun m => m = 0 ∨ B < m ∨ (m = B ∧ ∃ w, Satisfies f w))
      (satCost f [] B (B+1)) (satCost f [] B (B+1)) :=
  (single_exception f hB).realizes

end
end FullCuts
