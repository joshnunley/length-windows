import Flow.Ports
import Flow.PositiveRay

/-! A linear number of coordinates with short homogeneous constraints. -/

namespace FullCuts
open Finset Function
noncomputable section

open ExactThree SmallGrids

namespace Entries
variable {J K : Type} [Fintype K]

def test [Fintype J] [DecidableEq J] (s : K → J → ℤ) (z : J) (q : ℕ) :=
  ∑ k, s k - (q:ℤ) • unit z

theorem test_small [Fintype J] [DecidableEq J] (s : K → J → ℤ) (z : J) (q : ℕ)
    (hq : q ≤ 1) (hs : ∑ k, ∑ j, |s k j| ≤ 3) : small (test s z q) := by
  have hz : ∑ j, |(q:ℤ) * unit z j| = (q:ℤ) := by
    simp [unit,Pi.single_apply,apply_ite abs]
  unfold small test
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  calc
    _ ≤ ∑ j, ((∑ k, |s k j|) + |(q:ℤ) * unit z j|) := by
      apply sum_le_sum
      intro j _
      exact (abs_sub _ _).trans (add_le_add_left (abs_sum_le_sum_abs _ _) _)
    _ ≤ 4 := by rw [sum_add_distrib,hz,sum_comm];omega

theorem test_eval [Fintype J] [DecidableEq J] (s : K → J → ℤ) (z : J) (q : ℕ)
    (x : J → ℝ) :
    row (test s z q) ⬝ᵥ x = 0 ↔ ∑ k, row (s k) ⬝ᵥ x = x z * q := by
  have e : row (test s z q) = ∑ k, row (s k) - (q:ℝ) • row (unit z) := by
    funext j
    simp [test,row,Finset.sum_apply]
  rw [e,sub_dotProduct,sum_dotProduct,smul_dotProduct,eval_unit,smul_eq_mul,
    mul_comm (q:ℝ),sub_eq_zero]

variable {V W : Type} [Fintype V] [Fintype W] (L : Layers V Hue W)
open scoped Classical

abbrev Cell := {a : V × Hue × W // 0 < L.M a.1 a.2.2}
abbrev Index := Option (Cell L)

def site (v : V) (i : Hue) (w : W) : Index L → ℤ :=
  if h : 0 < L.M v w then unit (some ⟨(v,i,w),h⟩) else 0

def unpack (x : Index L → ℕ) (v : V) (i : Hue) (w : W) :=
  if h : 0 < L.M v w then x (some ⟨(v,i,w),h⟩) else 0

theorem site_eval (x : Index L → ℕ) (v i w) :
    row (site L v i w) ⬝ᵥ natVec x = unpack L x v i w := by
  by_cases h : 0 < L.M v w
  · simp only [site,unpack,dite_eq_left h,eval_unit,natVec]
  simp [site,unpack,h,row,dotProduct]

theorem site_size (hu : Wiring.Unit L) (v i w) :
    ∑ j, |site L v i w j| = (L.M v w : ℤ) := by
  have h := hu.2.1 v w
  by_cases e : 0 < L.M v w
  · simp only [site,dite_eq_left e]
    simp [unit,Pi.single_apply,apply_ite abs]
    omega
  simp [site,Nat.eq_zero_of_not_pos e]

def tests : Set (Index L → ℤ) :=
  {r | (∃ v i, test (fun w => site L v i w) none (L.R v i) = r) ∨
       (∃ v w, test (fun i => site L v i w) none (L.M v w) = r) ∨
       (∃ w i, test (fun v => site L v i w) none (L.C w i) = r)}

theorem small_all (hu : Wiring.Unit L) (hl : Balanced L) :
    ∀ r ∈ tests L, small r := by
  have h (f : Hue → ℕ) (hf : ∀ i, f i ≤ 1) : ∑ i, f i ≤ 3 :=
    (sum_le_sum (s:=univ) (fun i _ => hf i)).trans (by simp [Hue])
  rintro r (⟨v,i,rfl⟩|⟨v,w,rfl⟩|⟨w,i,rfl⟩)
  · apply test_small _ _ _ (hu.1 v i)
    simp only [site_size L hu, ← Nat.cast_sum,← hl.2.1 v]
    exact_mod_cast h _ (hu.1 v)
  · apply test_small _ _ _ (hu.2.1 v w)
    simp only [site_size L hu,← Nat.cast_sum]
    exact_mod_cast h _ (fun _ => hu.2.1 v w)
  apply test_small _ _ _ (hu.2.2 w i)
  simp only [site_size L hu, ← Nat.cast_sum,hl.2.2.1 w]
  exact_mod_cast h _ (hu.2.2 w)

theorem index_size (hu : Wiring.Unit L) (hl : Balanced L) :
    Fintype.card (Index L) ≤ 9 * Fintype.card V + 1 := by
  have h (v) : ∑ w, L.M v w ≤ 3 := by
    rw [← hl.2.1 v]
    exact (sum_le_sum (s:=univ) (fun i _ => hu.1 v i)).trans (by simp [Hue])
  have eq : Fintype.card (Cell L) = ∑ a : V × Hue × W, if 0 < L.M a.1 a.2.2 then 1 else 0 := by
    simp [Cell,Fintype.card_subtype]
  rw [Fintype.card_option,eq,Fintype.sum_prod_type,mul_comm]
  gcongr
  calc
    _ ≤ ∑ _v : V, 9 := by
      apply sum_le_sum
      intro v _
      rw [Fintype.sum_prod_type]
      have hw : ∑ w, (if 0 < L.M v w then 1 else 0) ≤ 3 :=
        (sum_le_sum (fun w _ => by split <;> omega)).trans (h v)
      exact (sum_le_sum (s:=univ) (fun _i : Hue => fun _ => hw)).trans (by simp [Hue])
    _ = _ := by simp

theorem table_from_ray {x : Index L → ℕ} (hx : Ray (tests L) (natVec x)) :
    Grid L (x none) := by
  refine ⟨unpack L x,?_,?_,?_⟩
  · intro v i
    have h := hx.2 _ (Or.inl ⟨v,i,rfl⟩)
    rw [test_eval] at h
    simp only [site_eval,natVec] at h
    exact_mod_cast h
  · intro v w
    have h := hx.2 _ (Or.inr (Or.inl ⟨v,w,rfl⟩))
    rw [test_eval] at h
    simp only [site_eval,natVec] at h
    exact_mod_cast h
  intro w i
  have h := hx.2 _ (Or.inr (Or.inr ⟨w,i,rfl⟩))
  rw [test_eval] at h
  simp only [site_eval,natVec] at h
  exact_mod_cast h

theorem ray_iff (m : ℕ) :
    Grid L m ↔ ∃ x, Ray (tests L) (natVec x) ∧ x none = m := by
  constructor
  · rintro ⟨a,hr,he,hc⟩
    let x : Index L → ℕ := fun j => match j with
      | none => m
      | some p => a p.1.1 p.1.2.1 p.1.2.2
    have hu (v i w) : unpack L x v i w = a v i w := by
      unfold unpack
      split
      · rfl
      next h =>
        have h₁ : a v i w ≤ ∑ j, a v j w := single_le_sum (f:=fun j => a v j w)
          (fun _ _ => Nat.zero_le _) (mem_univ i)
        rw [he,Nat.eq_zero_of_not_pos h,mul_zero] at h₁
        exact h₁.antisymm (Nat.zero_le _)|>.symm
    refine ⟨x,⟨fun _ => Nat.cast_nonneg _,?_⟩,rfl⟩
    rintro r (⟨v,i,rfl⟩|⟨v,w,rfl⟩|⟨w,i,rfl⟩)
    all_goals
      rw [test_eval]
      simp only [site_eval,hu,natVec,show x none = m from rfl]
    · exact_mod_cast hr v i
    · exact_mod_cast he v w
    exact_mod_cast hc w i
  rintro ⟨x,hx,rfl⟩
  exact table_from_ray L hx

end Entries

end
end FullCuts
