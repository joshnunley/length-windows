import Flow.Rotate

/-! Local allocation constraints on two- and three-color columns. -/

namespace FullCuts
open Finset Function
noncomputable section

abbrev Mix := Hue → ℕ

def vec (s : Hue) (a b c : ℕ) : Mix := fun i => if i = s then a else if i = s+1 then b else c

@[simp] theorem vec₀ (s a b c) : vec s a b c s = a := by simp [vec]
@[simp] theorem vec₁ (s a b c) : vec s a b c (s+1) = b := by fin_cases s <;> simp [vec]
@[simp] theorem vec₂ (s a b c) : vec s a b c (s+2) = c := by fin_cases s <;> simp [vec]

theorem color_cases (s i : Hue) : i = s ∨ i = s+1 ∨ i = s+2 := by
  fin_cases s <;> fin_cases i <;> decide

theorem rotated_sum (s : Hue) (f : Mix) : ∑ i, f i = f s + f (s+1) + f (s+2) := by
  rw [Fin.sum_univ_three]
  fin_cases s <;> simp <;> omega

theorem pick_vec (s d) : pick s d = vec s 1 (d-2) 1 := by
  ext i
  fin_cases s <;> fin_cases i <;> simp [pick,vec]

theorem pair_vec (s) : pair s = vec s 1 1 0 := by
  ext i
  fin_cases s <;> fin_cases i <;> decide

def front (s : Hue) (m x : ℕ) := vec s x (m-x) 0
def rear (s : Hue) (m x : ℕ) := vec s (m-x) x 0

def Full (m : ℕ) (a : Mix) := ∑ i, a i = m
def Joint (m : ℕ) (a b c : Mix) := ∀ i, a i + b i + c i = m
def Link (s : Hue) (m : ℕ) (a b : Mix) := ∀ i, a i + b i = m * pair s i

variable {m x y z : ℕ}

theorem front_full (s) (hx : x ≤ m) : Full m (front s m x) := by
  unfold Full front; rw [rotated_sum s]; simp; omega

theorem rear_full (s) (hx : x ≤ m) : Full m (rear s m x) := by
  unfold Full rear; rw [rotated_sum s]; simp; omega

theorem wired (s) (hx : x ≤ m) : Link s m (front s m x) (rear s m x) := by
  intro i
  rcases color_cases s i with rfl|rfl|rfl <;> simp [front,rear,pair_vec] <;> omega

theorem decode {s} {a b : Mix} (ha : Full m a) (hl : Link s m a b) :
    ∃ x, x ≤ m ∧ a = front s m x ∧ b = rear s m x := by
  have h₀ := hl s
  have h₁ := hl (s+1)
  have h₂ := hl (s+2)
  simp [pair_vec] at h₀ h₁ h₂
  unfold Full at ha
  rw [rotated_sum s] at ha
  refine ⟨a s,by omega,?_,?_⟩
  all_goals ext i; rcases color_cases s i with rfl|rfl|rfl
  all_goals first | (simp [front]; done) | (simp [rear]; done) | (simp only [front,rear,vec₀,vec₁,vec₂]; omega)

theorem reindex₁ (s : Hue) (a b c) : vec (s+1) a b c = vec s c a b := by
  ext i; fin_cases s <;> fin_cases i <;> simp [vec]

theorem reindex₂ (s : Hue) (a b c) : vec (s+2) a b c = vec s b c a := by
  ext i; fin_cases s <;> fin_cases i <;> simp [vec]

theorem front_iff (s : Hue) (hx : x ≤ m) (hy : y ≤ m) (hz : z ≤ m) :
    Joint m (front s m x) (front (s+2) m y) (front (s+1) m z) ↔ x=y ∧ y=z := by
  unfold Joint front
  rw [reindex₁,reindex₂]
  constructor
  · intro h
    have a := h s
    have b := h (s+1)
    simp at a b
    omega
  rintro ⟨rfl,rfl⟩ i
  rcases color_cases s i with rfl|rfl|rfl <;> simp <;> omega

theorem rear_iff (s : Hue) (hx : x ≤ m) (hy : y ≤ m) (hz : z ≤ m) :
    Joint m (rear (s+1) m x) (rear (s+2) m y) (rear s m z) ↔ x=y ∧ y=z := by
  unfold Joint rear
  rw [reindex₁,reindex₂]
  constructor
  · intro h
    have a := h s
    have b := h (s+1)
    simp at a b
    omega
  rintro ⟨rfl,rfl⟩ i
  rcases color_cases s i with rfl|rfl|rfl <;> simp <;> omega


def rest (s : Hue) (m x y : ℕ) := vec s x (m-x-y) y

theorem rest_joint (s) (h : x+y ≤ m) :
    Joint m (rear s m x) (front (s+1) m y) (rest s m x y) := by
  unfold Joint rear front rest
  rw [reindex₁]
  intro i
  rcases color_cases s i with rfl|rfl|rfl <;> simp <;> omega

theorem rest_full (s) (h : x+y ≤ m) : Full m (rest s m x y) := by
  unfold Full rest
  rw [rotated_sum s]
  simp
  omega

theorem left_recovered {s : Hue} {a : Mix} (hx : x ≤ m)
    (h : Joint m (rear s m x) (front (s+1) m y) a) : a s = x := by
  have hh := h s
  unfold rear front at hh
  rw [reindex₁] at hh
  simp at hh
  omega

@[simp] theorem flip₁ (s : Hue) : (s+2)+1 = s := by fin_cases s <;> decide
@[simp] theorem flip₂ (s : Hue) : (s+1)+2 = s := by fin_cases s <;> decide

theorem rotate₂ (s : Hue) : (s+1)+1 = s+2 := by fin_cases s <;> decide
theorem rotate₁ (s : Hue) : (s+2)+2 = s+1 := by fin_cases s <;> decide

end
end FullCuts
