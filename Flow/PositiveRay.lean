import Flow.IntegerRows

/-! Short integer points in nonnegative homogeneous systems. -/

namespace SmallGrids
open Matrix hiding row
open Finset Function ExactThree
noncomputable section

variable {I : Type} [Fintype I] {R : Set (I → ℤ)}
  {x y z : I → ℝ}

def live (x : I → ℝ) := univ.filter fun a => 0 < x a

@[simp] theorem mem_live (x : I → ℝ) (i : I) : i ∈ live x ↔ 0 < x i := by
  simp [live]

def Vanish (R : Set (I → ℤ)) (x : I → ℝ) := ∀ r ∈ R, row r ⬝ᵥ x = 0

def Ray (R : Set (I → ℤ)) (x : I → ℝ) : Prop := 0 ≤ x ∧ Vanish R x

theorem Vanish.diff (hx : Vanish R x) (hy : Vanish R y) (t : ℝ) :
    Vanish R (x - t • y) := by
  intro r hr
  rw [dotProduct_sub,dotProduct_smul,hx r hr,hy r hr,smul_zero,sub_zero]

theorem step (hx : Ray R x) (hy : Vanish R y) (hle : live y ⊆ live x)
    (hz : ∀ i, x i = 0 → y i = 0) (he : ∃ j, 0 < y j) :
    ∃ t : ℝ, 0 < t ∧ Ray R (x-t • y) ∧ live (x-t • y) ⊂ live x ∧
      ∀ j, 0 < y j → t*y j ≤ x j := by
  have hh : (live y).Nonempty := by
    obtain ⟨j,hj⟩ := he
    exact ⟨j,(mem_live y j).mpr hj⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image _ (fun a => x a / y a) hh
  let t := x j / y j
  have hjx := (mem_live _ _).mp (hle hj)
  have hjy := (mem_live _ _).mp hj
  have ht : 0 < t := div_pos hjx hjy
  have hb (i) : t*y i ≤ x i := by
    by_cases hi : 0 < y i
    · exact (le_div_iff₀ hi).mp (hmin i ((mem_live _ _).mpr hi))
    exact (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hi)).trans (hx.1 i)
  refine ⟨t,ht,⟨fun i => sub_nonneg.mpr (hb i),hx.2.diff hy t⟩,⟨?_,?_⟩,fun i _ => hb i⟩
  · intro i hi
    apply (mem_live _ _).mpr
    by_contra! h
    have h' := (mem_live _ _).mp hi
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h'
    have hx₀ : x i = 0 := le_antisymm h (hx.1 i)
    rw [hz i hx₀,mul_zero,sub_zero] at h'
    exact h.not_gt h'
  intro h
  have hh := (mem_live _ _).mp (h (hle hj))
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,t,div_mul_cancel₀ _ hjy.ne',
    sub_self,lt_self_iff_false] at hh

def Rigid (R : Set (I → ℤ)) (x : I → ℝ) (i : I) : Prop :=
  ∀ y, Vanish R y → y i = 0 → (∀ j, x j = 0 → y j = 0) → y = 0

theorem ray_min (hx : Ray R x) {i} (hi : 0 < x i) :
    ∃ y, Ray R y ∧ 0 < y i ∧ live y ⊆ live x ∧ Rigid R y i := by
  classical
  let P (n : ℕ) := ∃ y, Ray R y ∧ 0 < y i ∧ live y ⊆ live x ∧ (live y).card = n
  have he : ∃ n, P n := ⟨_,x,hx,hi,Subset.rfl,rfl⟩
  obtain ⟨y,hy,hyi,hle,hn⟩ := Nat.find_spec he
  refine ⟨y,hy,hyi,hle,?_⟩
  have hsign (z) (hz : Vanish R z) (hzi : z i = 0) (h0 : ∀ j, y j = 0 → z j = 0) :
      ∀ j, z j ≤ 0 := by
    intro j
    by_contra! hj
    have hl : live z ⊆ live y := by
      intro a ha
      rw [mem_live] at *
      exact (hy.1 a).lt_of_ne fun e => ha.ne' (h0 a e.symm)
    obtain ⟨t,_,hr,hlt,_⟩ := step hy hz hl h0 ⟨j,hj⟩
    have hh : 0 < (y - t • z) i := by simp [hzi,hyi]
    have hm : Nat.find he ≤ (live (y-t • z)).card :=
      Nat.find_min' he ⟨_,hr,hh,hlt.1.trans hle,rfl⟩
    exact (card_lt_card hlt).not_ge (hn.le.trans hm)
  intro z hz hzi h0
  have hu := hsign z hz hzi h0
  have hd := hsign (-z) (by
    intro r hr
    rw [dotProduct_neg,hz r hr,neg_zero]) (by simp [hzi]) (by
      intro j hj
      simp [h0 j hj])
  ext a
  exact le_antisymm (hu a) (neg_nonpos.mp (hd a))

theorem Rigid.by_scale {i} (h : Rigid R x i) (hx : Ray R x) (hi : 0 < x i)
    (hy : Vanish R y) (h0 : ∀ j, x j = 0 → y j = 0) :
    y = (y i / x i) • x := by
  apply sub_eq_zero.mp
  apply h _ (hy.diff hx.2 _)
  · simp [div_mul_cancel₀ _ hi.ne']
  intro j hj
  simp [hj,h0 j hj]

def natVec (u : I → ℕ) : I → ℝ := fun j => u j

theorem Rigid.lift (hr : ∀ r ∈ R, small r) {i} (h : Rigid R x i) (hx : Ray R x)
    (hi : 0 < x i) :
    ∃ u : I → ℕ, 0 < u i ∧ u i ≤ 4 ^ Fintype.card I ∧
      ∃ t : ℝ, 0 < t ∧ natVec u = t • x := by
  classical
  let S := R ∪ unit '' {j | x j = 0}
  have hs : ∀ r ∈ S, small r := by
    rintro r (hr'|⟨j,_,rfl⟩)
    · exact hr r hr'
    exact small_unit _
  have hy : Vanish S x := by
    rintro r (hr'|⟨j,hj,rfl⟩)
    · exact hx.2 _ hr'
    rwa [eval_unit]
  obtain ⟨M,k,hk,hs,hd,hw⟩ := row_basis S hs i hi.ne' hy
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

  have hv := hw _ (fun a ha => (hmul a).trans (ite_eq_right ha))
  have hz : Vanish R (row w) := fun r h' => hv r (Or.inl h')
  have he := h.by_scale hx hi hz (fun j hj => (eval_unit j _).symm.trans
    (hv _ (Or.inr ⟨j,hj,rfl⟩)))
  have hd' : row w i ≠ 0 := by simp [row,hwk,hd]
  refine ⟨fun j => (w j).natAbs,?_,?_,|row w i / x i|,abs_pos.mpr (div_ne_zero hd' hi.ne'),?_⟩
  · simp [hwk,hd]
  · change (w i).natAbs ≤ _
    rw [hwk]
    have hh := det_bound M hs
    rw [← Int.natCast_natAbs] at hh
    exact_mod_cast hh
  funext j
  calc
    _ = |row w j| := by simp [natVec,row]
    _ = |(row w i / x i) * x j| := congrArg abs (congrFun he j)
    _ = _ := by rw [abs_mul,abs_of_nonneg (hx.1 j)]; rfl

theorem short (hr : ∀ r ∈ R, small r) (hx : Ray R x) {i} (hi : 0 < x i) :
    ∃ u : I → ℕ, 0 < u i ∧ u i ≤ 4 ^ Fintype.card I ∧
      Ray R (natVec u) ∧ live (natVec u) ⊆ live x := by
  obtain ⟨y,hy,hy',hl,hd⟩ := ray_min hx hi
  obtain ⟨u,hu,hb,t,ht,he⟩ := hd.lift hr hy hy'
  refine ⟨u,hu,hb,⟨fun j => Nat.cast_nonneg _,?_⟩,?_⟩
  · intro r hr'
    rw [he,dotProduct_smul,hy.2 _ hr',smul_zero]
  apply Subset.trans _ hl
  intro j hj
  rw [he,mem_live,Pi.smul_apply,smul_eq_mul] at hj
  exact (mem_live _ _).mpr (pos_of_mul_pos_right hj ht.le)

theorem short_below (hr : ∀ r ∈ R, small r) (hx : Ray R x) {i} {n : ℕ}
    (hc : (live x).card ≤ n) (hi : (n:ℝ)*4^Fintype.card I < x i) :
    ∃ u : I → ℕ, 0 < u i ∧ u i ≤ 4 ^ Fintype.card I ∧
      Ray R (natVec u) ∧ natVec u ≤ x := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hi
    have := card_pos.mpr (show (live x).Nonempty from ⟨i,(mem_live _ _).mpr hi⟩)
    omega
  | succ n ih =>
    have hh : 0 < x i := lt_trans (by positivity) hi
    obtain ⟨u,hu,hb,hv,hle⟩ := short hr hx hh
    have hu' : 0 < natVec u i := Nat.cast_pos.mpr hu
    have hz (j) (hj : x j = 0) : natVec u j = 0 := by
      by_contra he
      have := (mem_live _ _).mp (hle ((mem_live _ _).mpr ((hv.1 j).lt_of_ne (Ne.symm he))))
      exact this.ne' hj
    obtain ⟨t,ht,htx,hlt,hle'⟩ := step hx hv.2 hle hz ⟨i,hu'⟩
    by_cases hk : 1 ≤ t
    · refine ⟨u,hu,hb,hv,fun j => ?_⟩
      by_cases h : 0 < natVec u j
      · exact (le_mul_of_one_le_left h.le hk).trans (hle' j h)
      exact (le_of_not_gt h).trans (hx.1 j)
    have hn : (live (x-t • natVec u)).card ≤ n :=
      Nat.le_of_lt_succ ((card_lt_card hlt).trans_le hc)
    have hbi : natVec u i ≤ (4:ℝ)^Fintype.card I := by unfold natVec;exact_mod_cast hb
    have hsub : (n:ℝ)*4^Fintype.card I < (x-t • natVec u) i := by
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      rw [Nat.cast_succ,add_mul,one_mul] at hi
      have he := mul_le_of_le_one_left hu'.le (le_of_not_ge hk)
      linarith
    obtain ⟨v,hv',hb',hr',hl'⟩ := ih htx hn hsub
    exact ⟨v,hv',hb',hr',hl'.trans fun j =>
      sub_le_self (x j) (mul_nonneg ht.le (hv.1 j))⟩

theorem split_large (hr : ∀ r ∈ R, small r) {x : I → ℕ} (hx : Ray R (natVec x)) {i}
    (hi : Fintype.card I * 4^Fintype.card I < x i) :
    ∃ u v, x = u + v ∧ Ray R (natVec u) ∧ Ray R (natVec v) ∧
      0 < u i ∧ 0 < v i := by
  obtain ⟨u,hu,hb,hr',hl⟩ := short_below hr hx (card_le_univ _) (i:=i)
    (by unfold natVec;exact_mod_cast hi)
  have hm : u ≤ x := fun j => Nat.cast_le (α:=ℝ) |>.mp (hl j)
  have h1 : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have hui : u i < x i := lt_of_le_of_lt (hb.trans (Nat.le_mul_of_pos_left _ h1)) hi
  let v := x - u
  refine ⟨u,v,?_,hr',⟨fun _ => Nat.cast_nonneg _,?_⟩,hu,Nat.sub_pos_of_lt hui⟩
  · funext j
    exact (Nat.add_sub_of_le (hm j)).symm
  rw [show natVec v = natVec x - (1:ℝ) • natVec u by
    rw [one_smul]
    funext j
    exact Nat.cast_sub (hm j)]
  exact hx.2.diff hr'.2 _

end
end SmallGrids
