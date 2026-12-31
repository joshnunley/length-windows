import Flow.Gates
import Flow.Narrow
import Flow.Prune

/-! Theorem 2(iii): on the lengths `2 ^ r + x` networks of polynomial order recognize the
same families of predicates as polynomial-size nondeterministic circuits. -/

namespace FullCuts
open Finset Function
noncomputable section
open scoped Classical

theorem num_eq_sum (L : ℕ) (x : Fin L → Bool) : num L x = ∑ i : Fin L, 2 ^ (i:ℕ) * (x i).toNat := by
  induction L with
  | zero => simp [num]
  | succ L ih =>
    rw [num,ih,Fin.sum_univ_succ,mul_sum,add_comm]
    simp only [Fin.val_zero,pow_zero,one_mul,comp_apply,Fin.val_succ,pow_succ]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    ring

theorem num_snoc (L : ℕ) (x : Fin L → Bool) :
    num (L+1) (Fin.snoc x true) = 2 ^ L + num L x := by
  rw [num_eq_sum,num_eq_sum,Fin.sum_univ_castSucc]
  simp [add_comm]

theorem num_false (L : ℕ) : num L (fun _ => false) = 0 := by
  rw [num_eq_sum]; simp

theorem readBits_ofFn {A : Type} {r : ℕ} (w : A → Bool) (e : Fin r → A) :
    readBits w (List.ofFn e) = num r (w ∘ e) := by
  induction r with
  | zero => simp [readBits,digits,num]
  | succ r ih =>
    rw [List.ofFn_succ]
    change 2 * readBits w (List.ofFn fun i => e i.succ) + (w (e 0)).toNat = _
    rw [ih]
    rfl

/-! ### A network from a formula -/

/-- Theorem 1 for a predicate given by a projected formula with `n` clauses. -/
theorem Projects.network {n r : ℕ} {p : (Fin r → Bool) → Prop} (h : Projects n p) :
    Realizes (fun m => m = 0 ∨ 2 * 2 ^ r ≤ m ∨ ∃ x, m = 2 ^ r + num r x ∧ p x)
      (66 * (28 * n + 14 * r + 25) + 6) (66 * (28 * n + 14 * r + 25) + 6) := by
  obtain ⟨T,f,hf,h⟩ := h
  have hr := window_graph f (List.ofFn (Sum.inl (α:=Fin r) (β:=T)))
  rw [List.length_ofFn] at hr
  refine (hr.mono (by omega) (by omega)).iff fun m => ?_
  refine or_congr_right (or_congr_right ⟨?_,?_⟩)
  · rintro ⟨x,hm,y,hy,he⟩
    refine ⟨x ∘ .inl,by rw [hm,readBits_ofFn],(h _).mpr ⟨y ∘ .inr,?_⟩⟩
    have : Sum.elim (x ∘ .inl) (y ∘ .inr) = y := by
      ext v
      rcases v with i | t
      · exact he _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
      rfl
    rwa [this]
  rintro ⟨x,hm,hp⟩
  obtain ⟨y,hy⟩ := (h x).mp hp
  exact ⟨Sum.elim x y,by rw [hm,readBits_ofFn]; rfl,_,hy,fun _ _ => rfl⟩

/-! ### A formula from a network -/

/-- Names for the check of a table: the input bits, two constants, and the table entries. -/
abbrev Entry (r : ℕ) (V W : Type) := Fin r ⊕ Bool ⊕ ((V × Hue × W) × Fin (r+1))

/-- Clauses for the check of a table on `V` and `W` with lengths of `r + 1` bits. -/
def tableCost (r v w : ℕ) :=
  16 + (v * 3 + (v * w + w * 3)) * ((v * w + v + w + 4) * (48 * (r+1) + 16))

theorem table_projects {V W : Type} [Fintype V] [Fintype W] {L : Layers V Hue W}
    (hu : Wiring.Unit L) (r : ℕ) :
    Projects (tableCost r (Fintype.card V) (Fintype.card W))
      fun x : Fin r → Bool => Grid L (2 ^ r + num r x) := by
  let one : Entry r V W := .inr (.inl true)
  let zero : Entry r V W := .inr (.inl false)
  let e (v : V) (i : Hue) (w : W) (j : Fin (r+1)) : Entry r V W := .inr (.inr ((v,i,w),j))
  -- the bits of a multiple of the length
  let c (k : ℕ) : Fin (r+1) → Entry r V W :=
    if k = 0 then fun _ => zero else Fin.snoc (fun i => .inl i) one
  have hc (k : ℕ) (hk : k ≤ 1) (x : Entry r V W → Bool) (h₁ : x one = true) (h₀ : x zero = false) :
      num (r+1) (x ∘ c k) = (2 ^ r + num r (x ∘ .inl)) * k := by
    interval_cases k
    · simp only [c,ite_true,mul_zero]
      rw [← num_false (r+1)]
      exact congrArg _ (funext fun _ => h₀)
    simp only [c,one_ne_zero,ite_false,mul_one]
    rw [← num_snoc]
    refine congrArg _ (funext fun j => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [h₁]
    simp
  let k := Fintype.card V * Fintype.card W + Fintype.card V + Fintype.card W + 4
  have small {I : Type} [Fintype I] (hk : Fintype.card I + 1 ≤ k) (a : I → Fin (r+1) → Entry r V W)
      (b : Fin (r+1) → Entry r V W) : Projects (k * (48 * (r+1) + 16)) fun x =>
        ∑ i, num (r+1) (x ∘ a i) = num (r+1) (x ∘ b) :=
    (projects_sum univ (r+1) a b).relax (Nat.mul_le_mul_right _ (by rwa [card_univ]))
  have h₁ := Projects.all (univ : Finset (V × Hue)) _
    (p:=fun p x => ∑ w, num (r+1) (x ∘ e p.1 p.2 w) = num (r+1) (x ∘ c (L.R p.1 p.2)))
    fun p _ => small (by simp only [k]; omega) _ _
  have h₂ := Projects.all (univ : Finset (V × W)) _
    (p:=fun p x => ∑ i, num (r+1) (x ∘ e p.1 i p.2) = num (r+1) (x ∘ c (L.M p.1 p.2)))
    fun p _ => small (by simp only [k,Hue,Fintype.card_fin]; omega) _ _
  have h₃ := Projects.all (univ : Finset (W × Hue)) _
    (p:=fun p x => ∑ v, num (r+1) (x ∘ e v p.2 p.1) = num (r+1) (x ∘ c (L.C p.1 p.2)))
    fun p _ => small (by simp only [k]; omega) _ _
  have h₄ := (Projects.three (fun u _ _ => u = true) one one one).both
    (Projects.three (fun u _ _ => u = false) zero zero zero)
  refine ((h₄.both ((h₁.both h₂).both h₃)).hide.relax ?_).congr fun x => ?_
  · simp only [card_univ,Fintype.card_prod,Hue,Fintype.card_fin,tableCost,k,add_mul]
    omega
  simp only [mem_univ,forall_const,Prod.forall]
  constructor
  · rintro ⟨y,⟨ho,hz⟩,⟨h₁,h₂⟩,h₃⟩
    refine ⟨fun v i w => num (r+1) (Sum.elim x y ∘ e v i w),fun v i => ?_,fun v w => ?_,
      fun w i => ?_⟩
    · rw [h₁ v i,hc _ (hu.1 v i) _ ho hz]; rfl
    · rw [h₂ v w,hc _ (hu.2.1 v w) _ ho hz]; rfl
    rw [h₃ w i,hc _ (hu.2.2 w i) _ ho hz]; rfl
  rintro ⟨a,h₁,h₂,h₃⟩
  have hm : 2 ^ r + num r x < 2 ^ (r+1) := by
    have := num_lt r x
    rw [pow_succ]; omega
  have ha (v i w) : a v i w < 2 ^ (r+1) := by
    refine lt_of_le_of_lt ?_ hm
    calc a v i w ≤ ∑ w, a v i w := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ w)
      _ = (2 ^ r + num r x) * L.R v i := h₁ v i
      _ ≤ (2 ^ r + num r x) * 1 := Nat.mul_le_mul_left _ (hu.1 v i)
      _ = _ := mul_one _
  choose b hb using fun v i w => num_onto (ha v i w)
  let y : Bool ⊕ ((V × Hue × W) × Fin (r+1)) → Bool :=
    Sum.elim id fun p => b p.1.1 p.1.2.1 p.1.2.2 p.2
  have hy (v i w) : num (r+1) (Sum.elim x y ∘ e v i w) = a v i w := hb v i w
  have ho : Sum.elim x y one = true := rfl
  have hz : Sum.elim x y zero = false := rfl
  refine ⟨y,⟨ho,hz⟩,⟨fun v i => ?_,fun v w => ?_⟩,fun w i => ?_⟩
  · simp only [hy]
    rw [h₁,hc _ (hu.1 v i) _ ho hz]; rfl
  · simp only [hy]
    rw [h₂,hc _ (hu.2.1 v w) _ ho hz]; rfl
  simp only [hy]
  rw [h₃,hc _ (hu.2.2 w i) _ ho hz]; rfl

/-- The lengths `2 ^ r + x` of a network with at most `n` vertices are described by a
projected formula with polynomially many clauses. -/
theorem Realizes.projects {S : ℕ → Prop} {n w : ℕ} (h : Realizes S n w) (r : ℕ) :
    Projects (2000 * ((n + 1) ^ 4 * (r + 1))) fun x : Fin r → Bool => S (2 ^ r + num r x) := by
  obtain ⟨V,W,hV,hW,L,d,hu,hl,hd,-,hn,-,hS⟩ := h
  refine ((table_projects hu r).relax ?_).congr fun x => ?_
  · rw [card_site] at hn
    generalize Fintype.card V = v at hn ⊢
    generalize Fintype.card W = w at hn ⊢
    have hv : v ≤ n + 1 := by omega
    have hw : w ≤ n + 1 := by omega
    have hvw : v * w ≤ (n+1) * (n+1) := Nat.mul_le_mul hv hw
    have h₁ : n + 1 ≤ (n+1) * (n+1) := Nat.le_mul_of_pos_left _ (by omega)
    have h₂ : 1 ≤ (n+1) * (n+1) := Nat.mul_pos (by omega) (by omega)
    have h₃ : v * 3 + (v * w + w * 3) ≤ 7 * ((n+1)*(n+1)) := by omega
    have h₄ : v * w + v + w + 4 ≤ 4 * ((n+1)*(n+1)) := by
      have : v + w + 6 ≤ n := by omega
      omega
    have h₅ : 48 * (r+1) + 16 ≤ 64 * (r+1) := by omega
    have h₆ : 1 ≤ (n+1)^4 * (r+1) := Nat.mul_pos (by positivity) (by omega)
    calc tableCost r v w ≤ 16 + 7 * ((n+1)*(n+1)) * (4 * ((n+1)*(n+1)) * (64 * (r+1))) :=
          Nat.add_le_add_left (Nat.mul_le_mul h₃ (Nat.mul_le_mul h₄ h₅)) _
      _ = 16 + 1792 * ((n+1)^4 * (r+1)) := by ring
      _ ≤ _ := by omega
  rw [← hS,unit_feasible hu hl hd,exact_protocol_iff hl]

/-! ### Families -/

/-- Predicates on `r` bits, for every `r`, accepted by nondeterministic circuits of
polynomial size. This is the class NP/poly. -/
def PolyCircuits (P : ∀ r, (Fin r → Bool) → Prop) : Prop :=
  ∃ p : Polynomial ℕ, ∀ r, ∃ c : Guess, c.size ≤ p.eval r ∧ ∀ x, P r x ↔ c.Accepts x

/-- Predicates on `r` bits, for every `r`, read off from the feasible lengths `2 ^ r + x` of
networks of polynomial order in the unit class. -/
def PolyNetworks (P : ∀ r, (Fin r → Bool) → Prop) : Prop :=
  ∃ p : Polynomial ℕ, ∀ r, ∃ (S : ℕ → Prop) (w : ℕ), Realizes S (p.eval r) w ∧
    ∀ x, P r x ↔ S (2 ^ r + num r x)

/-- Theorem 2(iii), nonuniform part. -/
theorem families (P : ∀ r, (Fin r → Bool) → Prop) : PolyNetworks P ↔ PolyCircuits P := by
  constructor
  · rintro ⟨p,h⟩
    refine ⟨6 * (2000 * ((p + 1) ^ 4 * (Polynomial.X + 1))) + 1,fun r => ?_⟩
    obtain ⟨S,w,hr,hP⟩ := h r
    obtain ⟨c,hc,h⟩ := (hr.projects r).guess
    refine ⟨c,hc.trans (le_of_eq ?_),fun x => (hP x).trans (h x)⟩
    simp
  rintro ⟨p,h⟩
  refine ⟨66 * (28 * (8 * p + 8) + 14 * Polynomial.X + 25) + 6,fun r => ?_⟩
  obtain ⟨c,hc,hP⟩ := h r
  have hr := ((c.projects r).relax (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hc) 8)).network
  refine ⟨_,_,hr.mono (le_of_eq (by simp)) le_rfl,fun x => (hP x).trans ?_⟩
  have hx := num_lt r x
  constructor
  · exact fun h => Or.inr (Or.inr ⟨x,rfl,h⟩)
  rintro (h | h | ⟨x',h,hp⟩)
  · have : 0 < 2 ^ r := by positivity
    omega
  · omega
  rwa [num_injective r (Nat.add_left_cancel h)]

end
end FullCuts
