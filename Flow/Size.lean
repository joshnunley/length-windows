import Flow.Dense
import Flow.Carries

/-! Size estimates for the dense construction. -/

namespace FullCuts
open Finset Function
noncomputable section
open scoped Classical

theorem cost_le (r : ℕ) : cost r ≤ 4 * r + 2 := by
  have := Nat.log2_le_self r
  unfold cost; omega

theorem rows_poly (b : ℕ) : 4 + 2 * b + b * (4 * b) ≤ 6 * 2 ^ b := by
  induction b with
  | zero => decide
  | succ b ih =>
    rcases Nat.lt_or_ge b 4 with h | h
    · interval_cases b <;> decide
    have h₁ : 4 * b ≤ b * b := Nat.mul_le_mul_right b h
    have h₂ : (b+1) * (4 * (b+1)) = b * (4*b) + 8 * b + 4 := by ring
    have h₃ : b * (4 * b) = 4 * (b * b) := by ring
    rw [pow_succ,h₂]
    omega

theorem patternRows_le (b : ℕ) : patternRows b ≤ 6 * 4 ^ b + 2 := by
  have h₁ (p : Finset (Fin b)) : 4 + 2 * p.card + ∑ r ∈ p, (cost r + 2) ≤ 6 * 2 ^ b := by
    have hp : p.card ≤ b := (card_le_univ p).trans (by rw [Fintype.card_fin])
    have hs : ∑ r ∈ p, (cost r + 2) ≤ p.card * (4 * b) := by
      refine sum_le_card_nsmul p _ _ fun r _ => ?_
      have := cost_le r
      have := r.isLt
      omega
    have := rows_poly b
    have := Nat.mul_le_mul_right (4*b) hp
    omega
  have h₂ := sum_le_card_nsmul (univ : Finset (Finset (Fin b))) _ _ fun p _ => h₁ p
  rw [card_univ,Fintype.card_finset,Fintype.card_fin,smul_eq_mul,sum_add_distrib,
    show 2^b * (6 * 2^b) = 6 * 4^b by
      rw [show 4 = 2*2 from rfl,mul_pow]; ring] at h₂
  unfold patternRows
  omega

/-- The residue length used with chunks of `K` blocks. -/
def residue (K : ℕ) := max 1 (K.log2 / 2)

theorem residue_pos (K : ℕ) : 0 < residue K := lt_of_lt_of_le one_pos (le_max_left _ _)

theorem residue_pow {K : ℕ} (hK : 0 < K) : 4 ^ residue K ≤ 4 * K := by
  unfold residue
  rcases le_total (K.log2/2) 1 with h | h
  · rw [max_eq_left h]; omega
  rw [max_eq_right h,show 4 = 2^2 from rfl,← pow_mul]
  refine le_trans (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)) ?_
  exact (Nat.log2_self_le hK.ne').trans (Nat.le_mul_of_pos_left _ (by decide))

theorem residue_le {K : ℕ} (hK : 0 < K) : residue K ≤ K := by
  have := Nat.log2_le_self K
  unfold residue
  exact max_le hK (by omega)

theorem residue_sq {K : ℕ} (hK : 0 < K) : residue K * residue K ≤ 4 * K := by
  refine le_trans ?_ (residue_pow hK)
  have h : residue K ≤ 2 ^ residue K := Nat.lt_two_pow_self.le
  calc _ ≤ 2 ^ residue K * 2 ^ residue K := Nat.mul_le_mul h h
    _ = _ := (mul_pow 2 2 _).symm

theorem residue_log (K : ℕ) : 2 + K ≤ 2 ^ (5 * residue K) := by
  have h₁ : K < 2 ^ (K.log2 + 1) := Nat.lt_log2_self
  have h₂ : K.log2 / 2 ≤ residue K := le_max_right _ _
  have h₃ := residue_pos K
  have h₄ : 2 ^ (K.log2 + 1) ≤ 2 ^ (5 * residue K - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h₅ : 2 ^ (5 * residue K) = 2 ^ (5 * residue K - 1) * 2 := by
    rw [← pow_succ]; congr 1; omega
  have h₆ : 2 ^ 1 ≤ 2 ^ (5 * residue K - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem chunkRows_le {K : ℕ} (hK : 0 < K) : chunkRows K (residue K) ≤ 52 * K := by
  have h₁ := patternRows_le (residue K)
  have h₂ := residue_pow hK
  have h₃ := cost_le (residue K)
  have h₄ := residue_le hK
  unfold chunkRows
  omega

/-- A monoid with positive generators up to `M` on chunks of `K` blocks. The order is
`O(M / log K)` and the pathwidth is `O(K)`. -/
theorem dense_size {K M : ℕ} (hK : 0 < K) (hM : K * K ≤ M) (G : Set ℕ)
    (hG : G ⊆ Set.Icc 1 M) : ∃ n, Realizes (· ∈ AddSubmonoid.closure G) n (719 * K) ∧
      n * residue K ≤ 11094 * M := by
  have hb := residue_pos K
  have hD : 0 < K * residue K := Nat.mul_pos hK hb
  let L := M / (K * residue K) + 1
  have hL : M < L * (K * residue K) := by
    rw [mul_comm]; exact Nat.lt_mul_div_succ M hD
  have h := dense_graph hK hb (fun s i r => K * residue K * s + (residue K * i + r) ∈ G) L
    fun i r h => by
      have := (hG h).1
      rwa [mul_zero,zero_add] at this
  have hR := chunkRows_le hK
  refine ⟨_,(h.mono le_rfl (by omega)).iff fun m => ?_,?_⟩
  · rw [combo_iff]
    have : {g | g ∈ G ∧ g < L * (K * residue K)} = G := by
      ext g
      exact ⟨fun h => h.1,fun h => ⟨h,(hG h).2.trans_lt hL⟩⟩
    rw [this]
  have h₁ : L * (K * residue K) ≤ M + K * residue K := by
    simp only [L,add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have h₂ : K * residue K ≤ M := (Nat.mul_le_mul_left K (residue_le hK)).trans hM
  have h₃ : L * chunkRows K (residue K) * residue K ≤ 104 * M := by
    calc _ ≤ L * (52 * K) * residue K := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left L hR)
      _ = 52 * (L * (K * residue K)) := by ring
      _ ≤ _ := by omega
  have h₄ : (K * residue K).log2 * residue K ≤ 4 * M := by
    calc _ ≤ K * residue K * residue K := Nat.mul_le_mul_right _ (Nat.log2_le_self _)
      _ = K * (residue K * residue K) := by ring
      _ ≤ K * (4 * K) := Nat.mul_le_mul_left K (residue_sq hK)
      _ = 4 * (K * K) := by ring
      _ ≤ _ := by omega
  have h₅ : residue K ≤ M := (Nat.le_mul_of_pos_left _ hK).trans h₂
  calc _ = 66 * (L * chunkRows K (residue K) * residue K) +
        660 * ((K * residue K).log2 * residue K) + 1590 * residue K := by ring
    _ ≤ _ := by omega

end
end FullCuts
