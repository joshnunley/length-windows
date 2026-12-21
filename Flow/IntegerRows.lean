import Mathlib

/-! Determinants and short integer witnesses in a system of sparse rows. -/
namespace ExactThree
open Finset Matrix Function
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def small (v : I → ℤ) : Prop := ∑ i, |v i| ≤ 4

def row (v : I → ℤ) : I → ℝ := fun i => v i

def unit (i : I) : I → ℤ := Pi.single i 1

theorem small_unit (i : I) : small (unit i) := by
  simp [unit, small, Pi.single_apply, apply_ite abs]

theorem eval_unit (i : I) (y : I → ℝ) : row (unit i) ⬝ᵥ y = y i := by
  simp [unit, row, dotProduct, Pi.single_apply]

theorem det_bound (M : Matrix I I ℤ) (h : ∀ i, small (M i)) :
    |M.det| ≤ (4:ℤ) ^ (Fintype.card I) := by
  let f : (I → I) → ℤ := fun u => ∏ i, |M i (u i)|
  let a : Equiv.Perm I → (I → I) := fun σ => σ
  have hi : Injective a := by
    intro σ τ eq
    exact Equiv.ext (congrFun eq)
  calc
    _ = |Mᵀ.det| := by rw [det_transpose]
    _ ≤ ∑ σ : Equiv.Perm I, |((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, M i (σ i)| := by
      rw [det_apply']
      simpa only [transpose_apply, Int.cast_id] using abs_sum_le_sum_abs
        (fun σ : Equiv.Perm I => ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, M i (σ i)) univ
    _ = ∑ σ, f (a σ) := by
      apply sum_congr rfl
      intro σ _
      rw [abs_mul, ← Int.natCast_natAbs, Int.units_natAbs, Nat.cast_one, one_mul]
      simp [f, a, Finset.abs_prod]
    _ = ∑ u ∈ univ.image a, f u := (sum_image hi.injOn).symm
    _ ≤ ∑ u, f u := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
       prod_nonneg fun _ _ => abs_nonneg _
    _ = ∏ i, ∑ j, |M i j| := (Fintype.prod_sum (fun i j => |M i j|)).symm
    _ ≤ ∏ _i : I, (4:ℤ) := prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      (fun i _ => h i)
    _ = _ := by simp

omit [DecidableEq I] in
theorem ann_span (S : Set (I → ℤ)) (y : I → ℝ)
    (h : ∀ r ∈ S, row r ⬝ᵥ y = 0)
    {v : I → ℝ} (hv : v ∈ Submodule.span ℝ (row '' S)) : v ⬝ᵥ y = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨r,hr,rfl⟩ := hv
    exact h r hr
  | zero => simp
  | add v w _ _ hv hw => rw [add_dotProduct, hv, hw, add_zero]
  | smul a v _ hv => rw [smul_dotProduct, hv, smul_zero]

theorem row_basis (R : Set (I → ℤ)) (hr : ∀ r ∈ R, small r)
    (i : I) {y : I → ℝ} (hi : y i ≠ 0) (hy : ∀ r ∈ R, row r ⬝ᵥ y = 0) :
    ∃ (M : Matrix I I ℤ) (j : I), M j = unit i ∧
      (∀ k, small (M k)) ∧ M.det ≠ 0 ∧
      ∀ z : I → ℝ, (∀ k, k ≠ j → row (M k) ⬝ᵥ z = 0) → ∀ r ∈ R, row r ⬝ᵥ z = 0 := by
  classical
  have hem : LinearIndepOn ℝ (@row I) ∅ := linearIndepOn_empty _ _
  obtain ⟨B,hBR,_,hsp,hind⟩ := exists_linearIndepOn_extension hem (Set.empty_subset R)
  have hBi : row (unit i) ∉ Submodule.span ℝ (row '' B) := by
    intro h
    exact hi ((eval_unit i y).symm.trans (ann_span B y (fun r hr => hy r (hBR hr)) h))
  let S := R ∪ Set.range (@unit I _)
  have hS : insert (unit i) B ⊆ S := by
    refine Set.insert_subset (Or.inr ⟨i,rfl⟩) ?_
    exact hBR.trans Set.subset_union_left
  obtain ⟨A,hAS,hBA,hsp',hind'⟩ := exists_linearIndepOn_extension (hind.insert hBi) hS
  let F : A → (I → ℝ) := fun a => row a.val
  have hli : LinearIndependent ℝ F := hind'
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range F) := by
    rw [← (Pi.basisFun ℝ I).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    have e : Set.range F = row '' A := (Set.range_comp row (Subtype.val : A → _)).trans (by rw [Subtype.range_coe])
    rw [e]
    have hu : (Pi.basisFun ℝ I) u = row (unit u) := by
      ext v
      simp [Pi.basisFun_apply, unit, row, Pi.single_apply]
    rw [hu]
    exact hsp' ⟨unit u, Or.inr ⟨u,rfl⟩, rfl⟩
  let _ : Finite A := hli.finite
  let _ := Fintype.ofFinite A
  let e : I ≃ A := Fintype.equivOfCardEq
    ((Module.finrank_pi ℝ).symm.trans (Module.finrank_eq_card_basis (Module.Basis.mk hli hspan)))
  let M : Matrix I I ℤ := Matrix.of fun k => (e k).val
  let j := e.symm ⟨unit i, hBA (Set.mem_insert _ _)⟩
  have hj : M j = unit i := by change (e j).val = _; simp [j]
  have hs (k) : small (M k) := by
    rcases hAS (e k).property with h | ⟨u,h⟩
    · exact hr _ h
    · change small (e k).val
      rw [← h]
      exact small_unit u
  have hdet : M.det ≠ 0 := by
    let f := Int.castRingHom ℝ
    have hlin : LinearIndependent ℝ (f.mapMatrix M).row := hli.comp e e.injective
    have hn := ((isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp hlin)).ne_zero
    rw [← f.map_det] at hn
    exact fun H => hn (by rw [H, map_zero])
  refine ⟨M,j,hj,hs,hdet,?_⟩
  intro z hz r hr'
  apply ann_span B z _ (hsp ⟨r,hr',rfl⟩)
  intro t ht
  let k := e.symm ⟨t, hBA (Set.mem_insert_of_mem _ ht)⟩
  have he : M k = t := by change (e k).val = _; simp [k]
  have hk : k ≠ j := by
    intro eq
    have ht' : t = unit i := by rw [← he,eq,hj]
    exact hBi (Submodule.subset_span ⟨t,ht,congrArg row ht'⟩)
  rw [← he]
  exact hz k hk

/-- A ratio forced on the kernel of sparse rows has an explicit bound
independent of the number of constraints. -/
theorem kernel_bound (R : Set (I → ℤ)) (hr : ∀ r ∈ R, small r)
    (i j : I) (N : ℕ) {y : I → ℝ} (hi : y i ≠ 0)
    (hy : ∀ r ∈ R, row r ⬝ᵥ y = 0)
    (hp : ∀ z : I → ℝ, (∀ r ∈ R, row r ⬝ᵥ z = 0) → z i = N * (z i - z j)) :
    N ≤ 4 ^ Fintype.card I := by
  obtain ⟨M,k,hk,hs,hd,hw⟩ := row_basis R hr i hi hy
  let w : I → ℤ := fun a => M.adjugate a k
  have hmul (a : I) : row (M a) ⬝ᵥ row w =
      if a = k then (M.det:ℝ) else 0 := by
    have h : (∑ t, M a t * w t) = if a = k then M.det else 0 := by
      change (M * M.adjugate) a k = _
      rw [mul_adjugate]
      by_cases e : a = k <;> simp [e]
    simpa only [dotProduct, row, Int.cast_sum, Int.cast_mul, apply_ite Int.cast,
      Int.cast_zero] using congrArg (Int.cast (R:=ℝ)) h
  have hwk : w i = M.det := by
    have h := hmul k
    rw [hk, eval_unit, ite_eq_left rfl] at h
    exact_mod_cast (show ((w i:ℤ):ℝ) = _ from h)
  have hz := hp (row w) (hw _ (fun a ha => (hmul a).trans (ite_eq_right ha)))
  have he : w i = (N:ℤ) * (w i - w j) := by
    unfold row at hz
    exact_mod_cast hz
  have hne : w i - w j ≠ 0 := by
    intro h
    rw [h, mul_zero, hwk] at he
    exact hd he
  have hpos : 1 ≤ |w i - w j| := by have := abs_pos.mpr hne; omega
  have hh := det_bound M hs
  have hN : (N:ℤ) ≤ |M.det| := by
    calc
      _ ≤ (N:ℤ) * |w i - w j| := le_mul_of_one_le_right (by positivity) hpos
      _ = |M.det| := by
        rw [← abs_of_nonneg (Int.natCast_nonneg N), ← abs_mul, ← he, hwk]
  exact_mod_cast hN.trans hh

omit [DecidableEq I] in
theorem can_step {S : Set (I → ℤ)} (hf : S.Finite)
    {y z : I → ℝ} (hy : ∀ r ∈ S, 0 ≤ row r ⬝ᵥ y)
    (hz : ∀ r ∈ S, row r ⬝ᵥ y = 0 → row r ⬝ᵥ z = 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ r ∈ S, 0 ≤ row r ⬝ᵥ (y + t • z)) ∧
       (∀ r ∈ S, 0 ≤ row r ⬝ᵥ (y - t • z)) := by
  have ex : ∃ t : ℝ, 0 < t ∧ ∀ r ∈ S, t * |row r ⬝ᵥ z| ≤ row r ⬝ᵥ y := by
    induction S, hf using Set.Finite.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | @insert r S _ _ ih =>
      obtain ⟨t,ht,h⟩ := ih (fun s hs => hy s (Set.mem_insert_of_mem _ hs))
        (fun s hs => hz s (Set.mem_insert_of_mem _ hs))
      have h₀ := hy r (Set.mem_insert _ _)
      by_cases h1 : row r ⬝ᵥ z = 0
      · exact ⟨t,ht,Set.forall_mem_insert.mpr ⟨by simp [h1,h₀], h⟩⟩
      have hp : 0 < row r ⬝ᵥ y :=
        h₀.lt_of_ne (fun h => h1 (hz r (Set.mem_insert _ _) h.symm))
      have hd := abs_pos.mpr h1
      refine ⟨min t (row r ⬝ᵥ y / |row r ⬝ᵥ z|), lt_min ht (div_pos hp hd),
        Set.forall_mem_insert.mpr ⟨(le_div_iff₀ hd).mp (min_le_right _ _), ?_⟩⟩
      exact fun s hs => (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans (h s hs)
  obtain ⟨t,ht,h⟩ := ex
  refine ⟨t,ht,?_,?_⟩
  · intro r hr
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hh := mul_le_mul_of_nonneg_left (neg_le_abs (row r ⬝ᵥ z)) ht.le
    linarith [h r hr]
  · intro r hr
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (le_abs_self _) ht.le).trans (h r hr))

theorem cone_bound (S : Set (I → ℤ)) (hf : S.Finite) (hr : ∀ r ∈ S, small r)
    (L : (I → ℝ) →ₗ[ℝ] ℝ) (i j : I) (N : ℕ)
    (hl : ∀ y, (∀ r ∈ S, 0 ≤ row r ⬝ᵥ y) → 0 ≤ L y)
    (hp : ∀ y, (∀ r ∈ S, 0 ≤ row r ⬝ᵥ y) → L y = 0 → y i = N * (y i - y j))
    {y : I → ℝ} (hi : y i ≠ 0) (hy : ∀ r ∈ S, 0 ≤ row r ⬝ᵥ y) (he : L y = 0) :
    N ≤ 4 ^ Fintype.card I := by
  let R := {r ∈ S | row r ⬝ᵥ y = 0}
  apply kernel_bound R (fun r h => hr r h.1) i j N hi (fun _ h => h.2)
  intro z hz
  obtain ⟨t,ht,h₁,h₂⟩ := can_step hf hy (z:=z) (fun r hr h0 => hz r ⟨hr,h0⟩)
  have h₃ := hl _ h₂
  have h₄ := hl _ h₁
  have h₅ : L (y + t • z) = 0 := by
    rw [map_sub] at h₃
    rw [map_add] at h₄ ⊢
    linarith
  have h₆ := hp _ h₁ h₅
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₆
  apply mul_left_cancel₀ ht.ne'
  linear_combination h₆ - hp y hy he

end
end ExactThree
