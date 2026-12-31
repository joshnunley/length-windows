import Flow.Size
import Flow.Count
import Flow.Program

/-! Theorem 3: the worst minimum order of a network for a monoid with generators up to `M`,
under a bound on the pathwidth. -/

namespace FullCuts
open Finset Function
noncomputable section
open scoped Classical

/-- The least number of vertices of a network for `P` with pathwidth at most `w`. -/
def minOrder (P : AddSubmonoid ℕ) (w : ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : Carries (· ∈ P) n w), (n : ℕ∞)

/-- The least number of vertices of a network for `P` without a bound on the pathwidth. -/
def freeOrder (P : AddSubmonoid ℕ) : ℕ∞ := ⨅ w, minOrder P w

/-- The conductor of a cofinite monoid. -/
def conductor (P : AddSubmonoid ℕ) : ℕ := sInf {a | ∀ m, a ≤ m → m ∈ P}

/-- Monoids with a generating set in `[1, M]`. -/
def Generated (M : ℕ) : Set (AddSubmonoid ℕ) :=
  {P | ∃ G ⊆ Set.Icc 1 M, P = AddSubmonoid.closure G}

/-- Cofinite monoids with a generating set in `[1, M]`. -/
def CofiniteGenerated (M : ℕ) : Set (AddSubmonoid ℕ) :=
  {P ∈ Generated M | (P : Set ℕ)ᶜ.Finite}

/-- Cofinite monoids with conductor at most `M`. -/
def Conducted (M : ℕ) : Set (AddSubmonoid ℕ) :=
  {P | (P : Set ℕ)ᶜ.Finite ∧ conductor P ≤ M}

theorem minOrder_le {P : AddSubmonoid ℕ} {w N : ℕ} :
    minOrder P w ≤ N ↔ ∃ n ≤ N, Carries (· ∈ P) n w := by
  constructor
  · intro h
    by_contra hh
    push Not at hh
    have : ((N+1 : ℕ) : ℕ∞) ≤ minOrder P w := by
      refine le_iInf₂ fun n hn => ?_
      have : N < n := by
        by_contra hnN
        exact hh n (not_lt.mp hnN) hn
      exact_mod_cast this
    have := this.trans h
    norm_cast at this
    omega
  rintro ⟨n,hn,h⟩
  exact (iInf₂_le n h).trans (by exact_mod_cast hn)

theorem freeOrder_le {P : AddSubmonoid ℕ} {N : ℕ} :
    freeOrder P ≤ N ↔ ∃ n ≤ N, ∃ w, Carries (· ∈ P) n w := by
  constructor
  · intro h
    by_contra hh
    push Not at hh
    have : ((N+1 : ℕ) : ℕ∞) ≤ freeOrder P := by
      refine le_iInf fun w => le_iInf₂ fun n hn => ?_
      have : N < n := by
        by_contra hnN
        exact hh n (not_lt.mp hnN) w hn
      exact_mod_cast this
    have := this.trans h
    norm_cast at this
    omega
  rintro ⟨n,hn,w,h⟩
  exact (iInf_le _ w).trans (minOrder_le.mpr ⟨n,hn,h⟩)

/-! ### Cofinite monoids -/

theorem conducted_iff {P : AddSubmonoid ℕ} {M : ℕ} :
    P ∈ Conducted M ↔ ∀ m, M ≤ m → m ∈ P := by
  constructor
  · rintro ⟨h,hc⟩ m hm
    have hne : {a | ∀ m, a ≤ m → m ∈ P}.Nonempty := by
      obtain ⟨a,ha⟩ := h.bddAbove
      refine ⟨a+1,fun m hm => ?_⟩
      by_contra hmP
      have := ha (show m ∈ (P : Set ℕ)ᶜ from hmP)
      omega
    exact Nat.sInf_mem hne m (hc.trans hm)
  intro h
  refine ⟨(Set.finite_lt_nat M).subset fun m hm => ?_,Nat.sInf_le h⟩
  by_contra hmM
  exact hm (h m (not_lt.mp hmM))

/-- A monoid containing everything from `c` on has a generating set below `2c`. -/
theorem generated_of_tail {P : AddSubmonoid ℕ} {c : ℕ} (hc : 0 < c) (h : ∀ m, c ≤ m → m ∈ P) :
    P = AddSubmonoid.closure {g | g ∈ P ∧ 0 < g ∧ g < 2 * c} := by
  apply le_antisymm
  · intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      rcases Nat.eq_zero_or_pos m with rfl | h₀
      · exact AddSubmonoid.zero_mem _
      by_cases h₁ : m < 2 * c
      · exact AddSubmonoid.subset_closure ⟨hm,h₀,h₁⟩
      have h₂ := AddSubmonoid.add_mem _ (ih (m-c) (by omega) (h _ (by omega)))
        (AddSubmonoid.subset_closure ⟨h c le_rfl,hc,by omega⟩)
      rwa [Nat.sub_add_cancel (by omega)] at h₂
  exact (AddSubmonoid.closure_le).mpr fun g hg => hg.1

theorem conducted_generated {M : ℕ} (hM : 0 < M) : Conducted M ⊆ Generated (2 * M) := by
  intro P hP
  exact ⟨_,fun g hg => ⟨hg.2.1,hg.2.2.le⟩,generated_of_tail hM (conducted_iff.mp hP)⟩

/-- The lengths zero, `b + i` for `i` in `T`, and everything from `2b` on. -/
def sparse (b : ℕ) (T : Finset (Fin b)) : AddSubmonoid ℕ where
  carrier := {m | m = 0 ∨ (∃ i ∈ T, m = b + i) ∨ 2 * b ≤ m}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro x y (rfl | hx) (rfl | hy)
    · exact Or.inl rfl
    · rw [zero_add]; exact Or.inr hy
    · rw [add_zero]; exact Or.inr hx
    have h₁ : b ≤ x := by rcases hx with ⟨i,-,rfl⟩ | h <;> omega
    have h₂ : b ≤ y := by rcases hy with ⟨i,-,rfl⟩ | h <;> omega
    exact Or.inr (Or.inr (by omega))

theorem sparse_tail (b : ℕ) (T : Finset (Fin b)) (m : ℕ) (hm : 2 * b ≤ m) : m ∈ sparse b T :=
  Or.inr (Or.inr hm)

theorem sparse_injective (b : ℕ) : Injective fun T : Finset (Fin b) => fun m => m ∈ sparse b T := by
  intro T T' h
  ext i
  have h₁ (T : Finset (Fin b)) : b + i ∈ sparse b T ↔ i ∈ T := by
    have hi := i.isLt
    constructor
    · rintro (h | ⟨j,hj,h⟩ | h)
      · omega
      · rwa [show i = j from Fin.ext (by omega)]
      omega
    exact fun h => Or.inr (Or.inl ⟨i,h,rfl⟩)
  rw [← h₁ T,← h₁ T']
  exact Eq.to_iff (congrFun h (b+i))

theorem sparse_conducted {M : ℕ} (T : Finset (Fin (M/4))) :
    sparse (M/4) T ∈ Conducted M :=
  conducted_iff.mpr fun m hm => sparse_tail _ _ _ (by omega)

theorem sparse_generated {M : ℕ} (hM : 0 < M) (T : Finset (Fin (M/4))) :
    sparse (M/4) T ∈ CofiniteGenerated M := by
  refine ⟨⟨_,?_,generated_of_tail (c:=max 1 (2 * (M/4))) (by omega) fun m hm =>
    sparse_tail _ _ _ (by omega)⟩,(sparse_conducted T).1⟩
  rintro g ⟨-,h₁,h₂⟩
  exact ⟨h₁,by omega⟩

/-! ### The two bounds -/

theorem log_two_add_pos (x : ℕ) : 1 ≤ Real.logb 2 (2 + x) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity),Real.rpow_one]
  have : (0:ℝ) ≤ x := Nat.cast_nonneg _
  linarith

theorem log_two_add_mono {x y : ℕ} (h : x ≤ y) :
    Real.logb 2 (2 + x) ≤ Real.logb 2 (2 + y) := by
  have : (x:ℝ) ≤ y := Nat.cast_le.mpr h
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)

/-- Counting gives an order of at least `M / (87 log (2 + min w M))`. -/
theorem lower_bound {M n w : ℕ}
    (h : ∀ T : Finset (Fin (M/4)), ∃ n' ≤ n, Carries (· ∈ sparse (M/4) T) n' w) :
    (M:ℝ) ≤ 87 * n * Real.logb 2 (2 + min w M) := by
  have hn : 1 ≤ n := by
    obtain ⟨n',hn,hc⟩ := h ∅
    have := hc.six_le
    omega
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hc := count_bound (sparse_injective (M/4)) h fun T =>
    ⟨2 * (M/4) + 1,by omega,sparse_tail _ _ _ (by omega)⟩
  rw [Fintype.card_finset,Fintype.card_fin] at hc
  have hl := log_two_add_pos (min w n)
  have hr : ((M/4 : ℕ) : ℝ) ≤ 21 * n * Real.logb 2 (2 + min w n) := by
    have h₁ : ((2:ℝ) ^ (M/4)) ≤ ((2 + (min w n : ℕ) : ℝ) ^ 7 * 2 ^ 14) ^ n := by exact_mod_cast hc
    have h₂ := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity) h₁
    rw [Real.logb_pow,Real.logb_pow,Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at h₂
    refine h₂.trans ?_
    push_cast at hl ⊢
    nlinarith
  have hM' : (M:ℝ) ≤ 4 * ((M/4 : ℕ) : ℝ) + 3 := by
    exact_mod_cast (show M ≤ 4 * (M/4) + 3 by omega)
  have hlM := log_two_add_pos (min w M)
  rcases le_total n M with hnM | hnM
  · have hm := log_two_add_mono (min_le_min_left w hnM)
    have h₃ : 1 ≤ n * Real.logb 2 (2 + (min w M : ℕ)) := one_le_mul_of_one_le_of_one_le hn' hlM
    have h₄ := mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ n)
    push_cast at hr hm h₃ h₄ ⊢
    linarith
  have h₅ : (M:ℝ) ≤ n := Nat.cast_le.mpr hnM
  have h₆ := mul_le_mul_of_nonneg_left hlM (by positivity : (0:ℝ) ≤ n)
  push_cast at h₆ ⊢
  linarith

/-- The dense construction gives an order of at most a constant times
`M / log (2 + min w M)` within pathwidth `w`. -/
theorem upper_bound {M w : ℕ} (hM : 0 < M) (hw : 719 ≤ w) (G : Set ℕ) (hG : G ⊆ Set.Icc 1 M) :
    ∃ n, Realizes (· ∈ AddSubmonoid.closure G) n w ∧
      (n:ℝ) * Real.logb 2 (2 + min w M) ≤ 700000 * M := by
  let K := min (w/719) M.sqrt
  have hK : 0 < K := lt_min (by omega) (Nat.sqrt_pos.mpr hM)
  have hKM : K * K ≤ M := (Nat.mul_le_mul (min_le_right _ _) (min_le_right _ _)).trans
    (Nat.sqrt_le M)
  obtain ⟨n,h,hn⟩ := dense_size hK hKM G hG
  refine ⟨n,h.mono le_rfl ?_,?_⟩
  · have : K ≤ w/719 := min_le_left _ _
    omega
  have hl : 2 + min w M ≤ (2 ^ (5 * residue K)) ^ 11 := by
    have h₁ := residue_log K
    refine le_trans ?_ (Nat.pow_le_pow_left h₁ 11)
    rcases le_total (w/719) M.sqrt with h | h
    · have hk : K = w/719 := min_eq_left h
      have h₂ : 2 + min w M ≤ 1024 * (2 + K) := by omega
      refine h₂.trans ?_
      rw [pow_succ]
      refine Nat.mul_le_mul_right _ ?_
      calc 1024 = 2 ^ 10 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_left (by omega) 10
    have hk : K = M.sqrt := min_eq_right h
    have h₂ := Nat.lt_succ_sqrt M
    rw [← hk] at h₂
    calc 2 + min w M ≤ (2 + K) ^ 2 := by
          have : (2 + K)^2 = (K+1)*(K+1) + 2 * K + 3 := by ring
          have h₃ : M < (K+1)*(K+1) := h₂
          omega
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hl' : Real.logb 2 (2 + min w M) ≤ 55 * residue K := by
    have h₁ : ((2:ℝ) + (min w M : ℕ)) ≤ 2 ^ (55 * residue K) := by
      rw [← pow_mul,show 5 * residue K * 11 = 55 * residue K by ring] at hl
      exact_mod_cast hl
    have h₂ := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity) h₁
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at h₂
    push_cast at h₂ ⊢
    exact h₂
  have hn' : (n:ℝ) * residue K ≤ 11094 * M := by exact_mod_cast hn
  calc _ ≤ (n:ℝ) * (55 * residue K) := mul_le_mul_of_nonneg_left hl' (by positivity)
    _ = 55 * (n * residue K) := by ring
    _ ≤ 55 * (11094 * M) := by linarith
    _ ≤ _ := by
      have : (0:ℝ) ≤ M := by positivity
      linarith

/-- The worst minimum order over a class of monoids. -/
def worst (C : Set (AddSubmonoid ℕ)) (w : ℕ) : ℕ∞ := ⨆ P ∈ C, minOrder P w

/-- The worst minimum order over a class of monoids without a bound on the pathwidth. -/
def worstFree (C : Set (AddSubmonoid ℕ)) : ℕ∞ := ⨆ P ∈ C, freeOrder P

/-- The three classes of monoids in Theorem 3. -/
def Classes (M : ℕ) : Set (Set (AddSubmonoid ℕ)) :=
  {Generated M,CofiniteGenerated M,Conducted M}

theorem classes_generated {M : ℕ} (hM : 0 < M) {C} (hC : C ∈ Classes M) :
    C ⊆ Generated (2 * M) := by
  have h : Generated M ⊆ Generated (2 * M) := by
    rintro _ ⟨G,hG,rfl⟩
    exact ⟨G,hG.trans (Set.Icc_subset_Icc_right (by omega)),rfl⟩
  rcases hC with rfl | rfl | rfl
  · exact h
  · exact fun P hP => h hP.1
  exact conducted_generated hM

theorem classes_sparse {M : ℕ} (hM : 0 < M) {C} (hC : C ∈ Classes M)
    (T : Finset (Fin (M/4))) : sparse (M/4) T ∈ C := by
  rcases hC with rfl | rfl | rfl
  · exact (sparse_generated hM T).1
  · exact sparse_generated hM T
  exact sparse_conducted T

/-- Every monoid in the classes has a network of the stated order in the unit class. -/
theorem classes_upper {M w : ℕ} (hM : 0 < M) (hw : 719 ≤ w) {C} (hC : C ∈ Classes M) {P}
    (hP : P ∈ C) : ∃ n, Realizes (· ∈ P) n w ∧
      (n:ℝ) ≤ 1400000 * (M / Real.logb 2 (2 + min w M)) := by
  obtain ⟨G,hG,rfl⟩ := classes_generated hM hC hP
  obtain ⟨n,h,hn⟩ := upper_bound (by omega : 0 < 2 * M) hw G hG
  refine ⟨n,h,?_⟩
  have h₁ := log_two_add_mono (min_le_min_left w (by omega : M ≤ 2 * M))
  have h₂ := log_two_add_pos (min w M)
  rw [← mul_div_assoc,le_div_iff₀ (by linarith)]
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ n)
  push_cast at hn h₃ ⊢
  linarith

theorem worst_bounds {M w : ℕ} (hM : 0 < M) (hw : 719 ≤ w) {C} (hC : C ∈ Classes M) :
    ∃ f : ℕ, worst C w = f ∧ 1/87 * (M / Real.logb 2 (2 + min w M)) ≤ f ∧
      f ≤ 1400000 * (M / Real.logb 2 (2 + min w M)) := by
  have hl : (0:ℝ) < Real.logb 2 (2 + min w M) := by
    have := log_two_add_pos (min w M)
    linarith
  have hb : (0:ℝ) ≤ 1400000 * (M / Real.logb 2 (2 + min w M)) := by positivity
  have hle : worst C w ≤ (⌊1400000 * (M / Real.logb 2 (2 + min w M))⌋₊ : ℕ) := by
    refine iSup₂_le fun P hP => ?_
    obtain ⟨n,h,hn⟩ := classes_upper hM hw hC hP
    obtain ⟨n',hn',h'⟩ := h.carries
    exact minOrder_le.mpr ⟨n',hn'.trans (Nat.le_floor hn),h'⟩
  obtain ⟨f,hf⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle)
  refine ⟨f,hf.symm,?_,?_⟩
  · have h := lower_bound (n:=f) (w:=w) fun T => minOrder_le.mp
      ((le_iSup₂ (f:=fun P (_ : P ∈ C) => minOrder P w) _ (classes_sparse hM hC T)).trans hf.ge)
    rw [one_div,inv_mul_le_iff₀ (by norm_num),div_le_iff₀ hl]
    exact h
  rw [← hf] at hle
  exact (Nat.le_floor_iff hb).mp (by exact_mod_cast hle)

theorem worstFree_bounds {M : ℕ} (hM : 0 < M) {C} (hC : C ∈ Classes M) :
    ∃ f : ℕ, worstFree C = f ∧ 1/87 * (M / Real.logb 2 (2 + M)) ≤ f ∧
      f ≤ 1400000 * (M / Real.logb 2 (2 + M)) := by
  have hl : (0:ℝ) < Real.logb 2 (2 + M) := by
    have := log_two_add_pos M
    linarith
  have hb : (0:ℝ) ≤ 1400000 * (M / Real.logb 2 (2 + M)) := by positivity
  have hle : worstFree C ≤ (⌊1400000 * (M / Real.logb 2 (2 + M))⌋₊ : ℕ) := by
    refine iSup₂_le fun P hP => ?_
    obtain ⟨n,h,hn⟩ := classes_upper hM (le_max_left 719 M) hC hP
    obtain ⟨n',hn',h'⟩ := h.carries
    refine freeOrder_le.mpr ⟨n',hn'.trans (Nat.le_floor ?_),_,h'⟩
    rwa [min_eq_right (le_max_right 719 M)] at hn
  obtain ⟨f,hf⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle)
  refine ⟨f,hf.symm,?_,?_⟩
  · have h := lower_bound (n:=f) (w:=max f M) fun T => by
      obtain ⟨n,hn,w,h⟩ := freeOrder_le.mp
        ((le_iSup₂ (f:=fun P (_ : P ∈ C) => freeOrder P) _ (classes_sparse hM hC T)).trans hf.ge)
      refine ⟨n,hn,?_⟩
      obtain ⟨X,hX,G,s,t,d,h₁,h₂,h₃,h₄,-,h₆⟩ := h
      exact ⟨X,hX,G,s,t,d,h₁,h₂,h₃,h₄,
        PathwidthLE.trivial G (by omega),h₆⟩
    rw [min_eq_right (le_max_right f M)] at h
    rw [one_div,inv_mul_le_iff₀ (by norm_num),div_le_iff₀ hl]
    exact h
  rw [← hf] at hle
  exact (Nat.le_floor_iff hb).mp (by exact_mod_cast hle)

/-- The size bounds of Theorem 3. The constants do not depend on the pathwidth bound, and the
same bounds hold for all monoids with generators up to `M`, for the cofinite ones among them,
and for cofinite monoids with conductor at most `M`. -/
theorem representation_size : ∃ (w₀ : ℕ) (c C : ℝ), 0 < c ∧ 0 < C ∧
    ∀ M : ℕ, 0 < M → ∀ C' ∈ Classes M,
      (∀ w, w₀ ≤ w → ∃ f : ℕ, worst C' w = f ∧ c * (M / Real.logb 2 (2 + min w M)) ≤ f ∧
        f ≤ C * (M / Real.logb 2 (2 + min w M))) ∧
      ∃ f : ℕ, worstFree C' = f ∧ c * (M / Real.logb 2 (2 + M)) ≤ f ∧
        f ≤ C * (M / Real.logb 2 (2 + M)) :=
  ⟨719,1/87,1400000,by norm_num,by norm_num,fun _ hM _ hC =>
    ⟨fun _ hw => worst_bounds hM hw hC,worstFree_bounds hM hC⟩⟩

/-- Positive generators need `O(1 + Σ log (1 + g))` vertices at pathwidth 215. -/
theorem list_size (l : List ℕ) (hl : ∀ g ∈ l, 0 < g) :
    ∃ n, Realizes (· ∈ AddSubmonoid.closure {g | g ∈ l}) n 215 ∧
      (n:ℝ) ≤ 1584 * (1 + (l.map fun g : ℕ => Real.logb 2 (1 + g)).sum) := by
  refine ⟨_,list_graph l,?_⟩
  have h : ((listRows l : ℕ) : ℝ) ≤ 24 * (l.map fun g : ℕ => Real.logb 2 (1 + g)).sum := by
    induction l with
    | nil => simp [listRows]
    | cons g l ih =>
      have h₁ := ih fun g hg => hl g (List.mem_cons_of_mem _ hg)
      have hg := hl g List.mem_cons_self
      have h₂ : (g.log2 : ℝ) ≤ Real.logb 2 (1 + g) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity),Real.rpow_natCast]
        have : 2 ^ g.log2 ≤ 1 + g := (Nat.log2_self_le hg.ne').trans (Nat.le_add_left _ _)
        exact_mod_cast this
      have h₃ : (1:ℝ) ≤ Real.logb 2 (1 + g) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity),Real.rpow_one]
        have : (1:ℝ) ≤ g := by exact_mod_cast hg
        linarith
      have h₄ : listRows (g :: l) = (g.log2 + 1) * 10 + 4 + listRows l := by simp [listRows]
      rw [h₄,List.map_cons,List.sum_cons]
      push_cast
      linarith
  push_cast
  linarith

end
end FullCuts
