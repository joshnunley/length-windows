import Flow.Tape

/-! Full delivery across a tight cut leaves no alphabet budget for feedback. -/

namespace FullCuts
open Finset Function
noncomputable section

theorem prod_closed {J : Type} [Fintype J] {f g : J → ℕ}
    (h : ∀ j, f j ≤ g j) (hg : ∀ j, 0 < g j) (he : ∏ j, g j ≤ ∏ j, f j) (j) :
    f j = g j := by
  classical
  apply (h j).eq_or_lt.resolve_right
  intro hl
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase univ f (mem_univ j)] at he
  have hp := prod_pos (s:=univ.erase j) (fun i _ => hg i)
  exact (not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul_left _ (prod_le_prod
    (fun i _ => h i))) (Nat.mul_lt_mul_of_pos_right hl hp))) he

variable {Ω I V W A B : Type} {n m : ℕ}

theorem saturated [Fintype Ω] (p : Ω) [Fintype A] [Fintype B]
    {F R : Tape Ω A B n} {c : A → B → ℕ} (h : Costs F R c m) (hi : Injective F.run)
    (hc : Fintype.card Ω = 2^(m * ∑ a, ∑ b, c a b)) :
    (∀ a b, Fintype.card (F.Letters a b) = 2^(m * c a b)) ∧
    (∀ a b, Fintype.card (R.Letters a b) = 1) := by
  classical
  let f := fun a b => Fintype.card (F.Letters a b)
  let g := fun a b => 2^(m * c a b)
  have hr (a b) : 0 < Fintype.card (R.Letters a b) := Fintype.card_pos_iff.mpr ⟨R.run p a b⟩
  have hf (a b) : f a b ≤ g a b :=
    (Nat.le_mul_of_pos_right _ (hr a b)).trans (h a b)
  have he : ∏ a, ∏ b, g a b ≤ ∏ a, ∏ b, f a b := by
    have h' : Fintype.card Ω ≤ Fintype.card (∀ a b, F.Letters a b) :=
      Fintype.card_le_of_injective F.run hi
    rw [hc] at h'
    simp only [Fintype.card_pi,mul_sum] at h'
    simpa only [f,g,prod_pow_eq_pow_sum,Fintype.card_pi] using h'
  have hp (a b) : 0 < g a b := by unfold g; positivity
  have ho := prod_closed (f:=fun a => ∏ b, f a b) (g:=fun a => ∏ b, g a b)
    (fun a => prod_le_prod fun b _ => hf a b) (fun a => prod_pos fun b _ => hp a b) he
  have eq (a b) : f a b = g a b := prod_closed (hf a) (hp a) (ho a).ge b
  refine ⟨eq, fun a b => le_antisymm ?_ (hr a b)⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < f a b by rw [eq]; exact hp _ _)
  rw [mul_one,eq]
  exact (by have hh := h a b; change f a b * _ ≤ g a b at hh; rw [eq] at hh; exact hh)

abbrev Msg (L : Layers V I W) (m : ℕ) (i : I) := Fin (2^(m * L.d i))

def Achieves (L : Layers V I W) (m : ℕ) : Prop :=
  ∃ n, ∃ U : Schedule V W (Msg L m) n, Costs U.x U.r L.R m ∧
    Costs U.z U.s L.M m ∧ Costs U.y U.t L.C m

variable [Fintype V] [Fintype I] [Fintype W] {L : Layers V I W}

theorem Achieves.grid (h : Achieves L m) (hl : Balanced L) : Grid L m := by
  classical
  obtain ⟨n,U,hx,hz,hy⟩ := h
  have hp (i) : Fintype.card (Msg L m i) = 2^(m * L.d i) := Fintype.card_fin _
  let p : ∀ i, Msg L m i := fun i => (of_binary (hp i)).some
  have e : (∑ i, L.d i) = ∑ v, ∑ i, L.R v i := by
    rw [sum_comm]; simp only [hl.1]
  have e' : (∑ i, L.d i) = ∑ v, ∑ w, L.M v w := e.trans (sum_congr rfl fun v _ => hl.2.1 v)
  have e'' : (∑ i, L.d i) = ∑ w, ∑ i, L.C w i := by
    rw [sum_comm]; simp only [hl.2.2.2]
  obtain ⟨hx',hr⟩ := saturated p hx U.x_inj (by rw [product_card hp,e])
  obtain ⟨hz',hs⟩ := saturated p hz U.z_inj (by rw [product_card hp,e'])
  obtain ⟨hy',ht⟩ := saturated p hy U.y_inj (by rw [product_card hp,e''])
  exact (feeds_iff hl hp hx' hz' hy').mp (U.feed_of_silent hr hs ht)

end
end FullCuts
