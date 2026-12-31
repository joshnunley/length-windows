import Flow.Reads

/-! The network statements behind Theorem 2: one length, whole tails, comparison of spectra
and counting. All of them hold for the windows of Theorem 1 and at bounded pathwidth. -/

namespace FullCuts
open Finset Function
noncomputable section
open scoped Classical

variable {A : Type}

/-- The input `x` on the designated variables `t` extends to a satisfying assignment. -/
def Extends (f : Formula A) (t : List A) (x : A → Bool) : Prop :=
  ∃ y, Satisfies f y ∧ ∀ i ∈ t, x i = y i

/-- Zero, the lengths `B + i` for the inputs `i` that extend to a satisfying assignment,
and all lengths from `R` on. -/
def InputWindow (f : Formula A) (t : List A) (B R m : ℕ) : Prop :=
  m = 0 ∨ R ≤ m ∨ ∃ x : A → Bool, m = B + readBits x t ∧ Extends f t x

theorem satWindow_iff (f : Formula A) (t : List A) (B R m : ℕ) :
    SatWindow f t B R m ↔ InputWindow f t B R m := by
  refine or_congr_right (or_congr_right ⟨?_,?_⟩)
  · rintro ⟨w,hw,h⟩
    exact ⟨w,h,w,hw,fun _ _ => rfl⟩
  rintro ⟨x,h,y,hy,he⟩
  refine ⟨y,hy,h.trans (congrArg (_ + ·) (digits_eq fun a ha => ?_))⟩
  rw [he a ha]

/-- Windows at pathwidth at most 535. The designated variables `t` and the others `t'` are
listed without repetition and contain all variables of the formula. The number of vertices
is at most a constant times `(c + 1)(h + 1)` for `c` clauses and `h` variables. -/
theorem narrow_window (f : Formula A) (t t' : List A) (hn : (t ++ t').Nodup)
    (hf : ∀ c ∈ f, ∀ i, (c i).1 ∈ t ++ t') :
    Realizes (InputWindow f t (2 ^ (t ++ t').length) (2 ^ (t ++ t').length + 2 ^ t.length))
      (4818 * ((f.length + 1) * ((t ++ t').length + 1))) 535 := by
  have hlen : t.length ≤ (t ++ t').length := by simp
  have ht : keep (· ∈ t) (t ++ t') = t := by
    have h₁ : keep (· ∈ t) t = t := keep_all fun a h => h
    have h₂ : keep (· ∈ t) t' = [] := keep_none fun a h h' =>
      (List.disjoint_of_nodup_append hn) h' h
    unfold keep at h₁ h₂ ⊢
    rw [List.filter_append,h₁,h₂,List.append_nil]
  generalize hh : (t ++ t').length = h at hlen
  have hr : 2 ^ t.length ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hlen
  have hR : 0 < 2 ^ h + 2 ^ t.length := by positivity
  have p := narrow_shift f (t ++ t') t hn hf (B:=2^h) (R:=2^h + 2^t.length) (by rw [hh])
    hR (by omega)
  rw [ht,hh] at p
  refine (p.mono ?_ le_rfl).iff fun m => satWindow_iff _ _ _ _ _
  have h₁ : (2 ^ h).log2 = h := Nat.log2_two_pow
  have h₂ : (2 ^ h + 2 ^ t.length).log2 ≤ h + 1 := by
    have : 2 ^ h + 2 ^ t.length ≤ 2 ^ (h+1) := by rw [pow_succ]; omega
    calc _ ≤ (2 ^ (h+1)).log2 := by
          rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
          exact Nat.log_mono_right this
      _ = _ := Nat.log2_two_pow
  have h₃ : (f.length + 1) * (h + 1) = f.length * h + f.length + h + 1 := by ring
  have h₄ : f.length * (22 * h + 48) = 22 * (f.length * h) + 48 * f.length := by ring
  unfold narrowCost lastRows
  rw [h₁,h₃,h₄]
  omega

/-- All variables that occur in a formula. -/
def Formula.names (f : Formula A) : List A := f.flatMap fun c => List.ofFn fun i => (c i).1

theorem Formula.mem_names {f : Formula A} {c : Disj A} (hc : c ∈ f) (i : Fin 3) :
    (c i).1 ∈ f.names :=
  List.mem_flatMap.mpr ⟨c,hc,List.mem_ofFn.mpr ⟨i,rfl⟩⟩

theorem Formula.length_names (f : Formula A) : f.names.length = 3 * f.length := by
  unfold Formula.names
  induction f with
  | nil => rfl
  | cons c f ih => rw [List.flatMap_cons,List.length_append,ih]; simp; ring

/-- The other variables of a formula. -/
def others (f : Formula A) (t : List A) : List A := keep (· ∉ t) f.names.dedup

theorem others_spec (f : Formula A) {t : List A} (ht : t.Nodup) :
    (t ++ others f t).Nodup ∧ (∀ c ∈ f, ∀ i, (c i).1 ∈ t ++ others f t) ∧
      (t ++ others f t).length ≤ t.length + 3 * f.length := by
  refine ⟨?_,fun c hc i => ?_,?_⟩
  · refine List.nodup_append'.mpr ⟨ht,(List.nodup_dedup _).filter _,fun a h h' => ?_⟩
    exact (mem_keep.mp h').2 h
  · rw [List.mem_append]
    by_cases h : (c i).1 ∈ t
    · exact Or.inl h
    exact Or.inr (mem_keep.mpr ⟨List.mem_dedup.mpr (Formula.mem_names hc i),h⟩)
  rw [List.length_append]
  refine Nat.add_le_add_left ?_ _
  rw [← f.length_names]
  exact (List.length_filter_le _ _).trans (List.dedup_sublist _).length_le

/-- For every formula there is a bounded-pathwidth window with polynomially many vertices. -/
theorem narrow_window_all (f : Formula A) {t : List A} (ht : t.Nodup) :
    ∃ h, t.length ≤ h ∧ h ≤ t.length + 3 * f.length ∧
      Realizes (InputWindow f t (2 ^ h) (2 ^ h + 2 ^ t.length))
        (4818 * ((f.length + 1) * (h + 1))) 535 := by
  obtain ⟨h₁,h₂,h₃⟩ := others_spec f ht
  exact ⟨_,by simp,h₃,narrow_window f t _ h₁ h₂⟩

/-! ### Reading the answers from the spectrum -/

theorem inputWindow_at (f : Formula A) (t : List A) {B : ℕ} (hB : 0 < B) (x : A → Bool) :
    InputWindow f t B (B + 2 ^ t.length) (B + readBits x t) ↔ Extends f t x := by
  have hx := readBits_lt x t
  constructor
  · rintro (h | h | ⟨x',h,y,hy,he⟩)
    · omega
    · omega
    refine ⟨y,hy,fun i hi => ?_⟩
    rw [readBits_exact (Nat.add_left_cancel h) i hi]
    exact he i hi
  exact fun h => Or.inr (Or.inr ⟨x,rfl,h⟩)

/-- One length decides satisfiability. -/
theorem inputWindow_single (f : Formula A) {B : ℕ} (hB : 0 < B) :
    InputWindow f [] B (B + 2 ^ ([] : List A).length) B ↔ ∃ y, Satisfies f y := by
  have h := inputWindow_at f [] hB fun _ => false
  simp only [readBits,digits,add_zero] at h
  rw [h]
  simp [Extends]

/-- A whole tail decides a universal-existential question. -/
theorem inputWindow_tail (f : Formula A) {t : List A} (ht : t.Nodup) {B : ℕ} (hB : 0 < B) :
    (∀ m, B ≤ m → InputWindow f t B (B + 2 ^ t.length) m) ↔ ∀ x, Extends f t x := by
  constructor
  · exact fun h x => (inputWindow_at f t hB x).mp (h _ (Nat.le_add_right _ _))
  intro h m hm
  by_cases hR : B + 2 ^ t.length ≤ m
  · exact Or.inr (Or.inl hR)
  obtain ⟨x,hx⟩ := readBits_onto t ht (n:=m - B) (by omega)
  have := (inputWindow_at f t hB x).mpr (h x)
  rwa [hx,Nat.add_sub_of_le hm] at this

/-- The number of feasible lengths in the window is the number of inputs that extend to a
satisfying assignment. Inputs are given by their values on the designated variables. -/
theorem inputWindow_count (f : Formula A) {t : List A} (ht : t.Nodup) {B : ℕ} (hB : 0 < B) :
    ((Ico B (B + 2 ^ t.length)).filter (InputWindow f t B (B + 2 ^ t.length))).card =
      (univ.filter fun x : Fin t.length → Bool =>
        ∃ y, Satisfies f y ∧ ∀ i, x i = y (t.get i)).card := by
  have ext (x : Fin t.length → Bool) : ∃ z : A → Bool, ∀ i, z (t.get i) = x i :=
    ⟨fun a => if h : ∃ i, t.get i = a then x h.choose else false,fun i => by
      have h : ∃ j, t.get j = t.get i := ⟨i,rfl⟩
      simp only [h,dite_true]
      exact congrArg x (List.nodup_iff_injective_get.mp ht h.choose_spec)⟩
  choose z hz using ext
  have agree (x : Fin t.length → Bool) (y : A → Bool) :
      (∀ i ∈ t, z x i = y i) ↔ ∀ i, x i = y (t.get i) := by
    constructor
    · exact fun h i => (hz x i).symm.trans (h _ (List.get_mem t i))
    intro h a ha
    obtain ⟨i,rfl⟩ := List.get_of_mem ha
    exact (hz x i).trans (h i)
  symm
  refine card_bij (fun x _ => B + readBits (z x) t) (fun x hx => ?_) (fun x _ x' _ h => ?_)
    fun m hm => ?_
  · obtain ⟨y,hy,he⟩ := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_right _ _,?_⟩,?_⟩
    · exact Nat.add_lt_add_left (readBits_lt _ _) _
    exact (inputWindow_at f t hB _).mpr ⟨y,hy,(agree x y).mpr he⟩
  · funext i
    rw [← hz x i,← hz x' i]
    exact readBits_exact (Nat.add_left_cancel h) _ (List.get_mem t i)
  obtain ⟨hm,hw⟩ := mem_filter.mp hm
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hm
  rcases hw with h | h | ⟨x,rfl,y,hy,he⟩
  · omega
  · omega
  refine ⟨fun i => x (t.get i),mem_filter.mpr ⟨mem_univ _,y,hy,fun i =>
    he _ (List.get_mem t i)⟩,?_⟩
  refine congrArg (B + ·) (digits_eq fun a ha => ?_)
  obtain ⟨i,rfl⟩ := List.get_of_mem ha
  rw [hz]

/-- The number of missing lengths in the window is the number of inputs without a satisfying
extension. -/
theorem inputWindow_missing (f : Formula A) {t : List A} (ht : t.Nodup) {B : ℕ} (hB : 0 < B) :
    ((Ico B (B + 2 ^ t.length)).filter fun m => ¬ InputWindow f t B (B + 2 ^ t.length) m).card =
      (univ.filter fun x : Fin t.length → Bool =>
        ¬ ∃ y, Satisfies f y ∧ ∀ i, x i = y (t.get i)).card := by
  have h₁ := card_filter_add_card_filter_not (s:=Ico B (B + 2 ^ t.length))
    (InputWindow f t B (B + 2 ^ t.length))
  have h₂ := card_filter_add_card_filter_not (s:=(univ : Finset (Fin t.length → Bool)))
    (fun x => ∃ y, Satisfies f y ∧ ∀ i, x i = y (t.get i))
  rw [inputWindow_count f ht hB,Nat.card_Ico] at h₁
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at h₂
  omega

end
end FullCuts
