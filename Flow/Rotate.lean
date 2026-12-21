import Flow.Ports

/-! Three rotations of each occurrence keep all individual capacities equal to one. -/

namespace FullCuts
open Finset Function
noncomputable section

variable {H J : Type}

def fiber [Fintype H] [DecidableEq J] (r : H → J) (j : J) : Finset H :=
  univ.filter (fun h => r h = j)

structure Plan (H J : Type) [Fintype H] [DecidableEq J] where
  r : H → J
  σ : Equiv.Perm H
  τ : Equiv.Perm H
  ht : ∀ h, r (τ h) = r h
  hn : ∀ h, τ h ≠ h
  size : ∀ j, (fiber r j).card = 2 ∨ (fiber r j).card = 3

abbrev Tag (H : Type) := H × Hue
abbrev Row (H : Type) := Tag H ⊕ Tag H ⊕ Tag H
abbrev Col (H J : Type) := Tag H ⊕ Tag H ⊕ Tag H ⊕ Tag H ⊕ Tag J

abbrev P (p : Tag H) : Row H := .inl p
abbrev N (p : Tag H) : Row H := .inr (.inl p)
abbrev V (p : Tag H) : Row H := .inr (.inr p)

abbrev A (p : Tag H) : Col H J := .inl p
abbrev B (p : Tag H) : Col H J := .inr (.inl p)
abbrev C (p : Tag H) : Col H J := .inr (.inr (.inl p))
abbrev D (p : Tag H) : Col H J := .inr (.inr (.inr (.inl p)))
abbrev E (p : Tag J) : Col H J := .inr (.inr (.inr (.inr p)))

def pick (s : Hue) (d : ℕ) (i : Hue) : ℕ := if i = s + 1 then d - 2 else 1
def pair (s i : Hue) : ℕ := pick (s+1) 2 i

namespace Plan
variable [Fintype H] [DecidableEq J] (F : Plan H J)

def width (j) := (fiber F.r j).card

def Solves (m : ℕ) (x : H → ℕ) : Prop :=
  (∀ h, x (F.σ h) = x h) ∧ (∀ j, ∑ h ∈ fiber F.r j, x h = m)

def shift : Equiv.Perm (Tag H) := F.τ.prodCongr (Equiv.refl _)

def turn : Equiv.Perm (Tag H) where
  toFun p := (if p.2 = 2 then F.σ p.1 else p.1, p.2 + 1)
  invFun p := (if p.2 = 0 then F.σ.symm p.1 else p.1,p.2 + 2)
  left_inv := by rintro ⟨h,i⟩; fin_cases i <;> simp
  right_inv := by rintro ⟨h,i⟩; fin_cases i <;> simp

def port : Row H → Hue → Col H J
  | .inl p => ![A p,C p,D p]
  | .inr (.inl p) => ![B (F.shift.symm p),C p,D (F.turn.symm p)]
  | .inr (.inr p) => ![A p,B p,E (F.r p.1,p.2)]

def quota : Col H J → Hue → ℕ
  | .inl p => pair p.2
  | .inr (.inl p) => pair (p.2 + 1)
  | .inr (.inr (.inl p)) => pair (p.2 + 2)
  | .inr (.inr (.inr (.inl p))) => pair (p.2 + 1)
  | .inr (.inr (.inr (.inr p))) => pick p.2 (F.width p.1)

theorem separate (v : Row H) : Injective (F.port v) := by
  intro a b h
  rcases v with p|p|p <;> fin_cases a <;> fin_cases b <;> first | rfl | simp [port,A,B,C,D,E] at h

def wiring : Wiring (Row H) (Col H J) := ⟨F.port,F.quota,F.separate⟩

theorem quota_unit (w : Col H J) (i) : F.quota w i ≤ 1 := by
  rcases w with p|p|p|p|p
  all_goals simp only [quota,pair,pick]
  all_goals split <;> try decide
  have h := F.size p.1
  unfold width
  omega

open scoped Classical

def network := F.wiring.net

theorem unit : Wiring.Unit F.network := F.wiring.unit F.quota_unit

end Plan

end
end FullCuts
