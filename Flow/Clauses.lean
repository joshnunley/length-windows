import Flow.Cycles

/-! Compilation of pairs and triples, including repeated names. -/

namespace FullCuts
open Finset Function
noncomputable section

open scoped Classical
variable {X Y : Type}

inductive Clause (X : Type)
  | two (a b : X)
  | three (a b c : X)

namespace Clause

def run (x : X → ℕ) : Clause X → ℕ
  | .two a b => x a + x b
  | .three a b c => x a + x b + x c

def map (f : X → Y) : Clause X → Clause Y
  | .two a b => .two (f a) (f b)
  | .three a b c => .three (f a) (f b) (f c)

@[simp] theorem run_map (x : Y → ℕ) (f : X → Y) (c) :
    run x (map f c) = run (x ∘ f) c := by cases c <;> rfl

def arity : Clause X → ℕ
  | .two _ _ => 2
  | .three _ _ _ => 3

def label : (c : Clause X) → Fin c.arity → X
  | .two a b => ![a,b]
  | .three a b c => ![a,b,c]

theorem run_eq (x : X → ℕ) (c : Clause X) : ∑ i, x (c.label i) = c.run x := by
  cases c
  · exact Fin.sum_univ_two _
  exact Fin.sum_univ_three _

end Clause

abbrev System (X : Type) := List (Clause X)

def Valid (s : System X) (m : ℕ) (x : X → ℕ) := ∀ c ∈ s, c.run x = m

theorem Valid.iff_get (s : System X) (m) (x : X → ℕ) :
    Valid s m x ↔ ∀ i, (s.get i).run x = m := by
  refine ⟨fun h i => h _ (List.get_mem _ i),fun h c hc => ?_⟩
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
  exact h i

variable (s : System X)

abbrev Occ := Σ j : Fin s.length, Fin (s.get j).arity
def name (a : Occ s) : X := (s.get a.1).label a.2

theorem sum_occ {J : Type} [Fintype J] [DecidableEq J] {a : J → ℕ}
    (j : J) (f : (Σ i, Fin (a i)) → ℕ) :
    ∑ p ∈ fiber Sigma.fst j, f p = ∑ i, f ⟨j,i⟩ := by
  rw [fiber,sum_filter,Fintype.sum_sigma]
  rw [sum_eq_single j]
  · simp
  · intro i _ hi; simp [hi]
  simp

theorem counts (j : Fin s.length) :
    (fiber (Sigma.fst : Occ s → _) j).card = (s.get j).arity := by
  simpa using sum_occ (a:=fun k => (s.get k).arity) j (fun _ => 1)

theorem card_occ :
    2 * s.length ≤ Fintype.card (Occ s) ∧ Fintype.card (Occ s) ≤ 3 * s.length := by
  simp only [Occ,Fintype.card_sigma,Fintype.card_fin]
  have h (j) : 2 ≤ (s.get j).arity ∧ (s.get j).arity ≤ 3 := by
    cases s.get j <;> norm_num [Clause.arity]
  have h₁ := sum_le_sum (s:=univ) fun j _ => (h j).1
  have h₂ := sum_le_sum (s:=univ) fun j _ => (h j).2
  simpa [mul_comm] using And.intro h₁ h₂

theorem make_plan :
    ∃ F : Plan (Occ s) (Fin s.length),
    ∀ m, (∃ y, F.Solves m y) ↔ ∃ x, Valid s m x := by
  have hsize (j : Fin s.length) :
      (fiber (Sigma.fst : Occ s → _) j).card = 2 ∨
      (fiber (Sigma.fst : Occ s → _) j).card = 3 := by
    rw [counts]; cases s.get j <;> simp [Clause.arity]
  obtain ⟨σ,hσ⟩ := cycles (name s)
  obtain ⟨τ,ht,hn⟩ := scramble (Sigma.fst : Occ s → _) fun j => by
    have := hsize j; omega
  refine ⟨⟨Sigma.fst,σ,τ,ht,hn,hsize⟩,fun m => ?_⟩
  have eq (x : X → ℕ) (j : Fin s.length) :
      ∑ p ∈ fiber (Sigma.fst : Occ s → _) j, x (name s p) = (s.get j).run x :=
    (sum_occ j _).trans (Clause.run_eq _ _)
  constructor
  · rintro ⟨y,hy,hs⟩
    obtain ⟨x,hx⟩ := (hσ y).mp hy
    refine ⟨x,(Valid.iff_get _ _ _).mpr fun j => ?_⟩
    rw [← eq]
    exact (sum_congr rfl fun p _ => (hx p).symm).trans (hs j)
  rintro ⟨x,hx⟩
  exact ⟨fun p => x (name s p),(hσ _).mpr ⟨x,fun _ => rfl⟩,fun j =>
    (eq x j).trans ((Valid.iff_get _ _ _).mp hx j)⟩


/-- A simple three-pair instance with exactly the indicated spectrum, counting
all vertices including the six terminals. Every nonterminal has degree at most six. -/
def Represents (T : ℕ → Prop) (budget : ℕ) : Prop :=
  ∃ (U W : Type) (_ : Fintype U) (_ : Fintype W) (L : Layers U Hue W),
    Wiring.Unit L ∧ Balanced L ∧ 0 < Fintype.card U ∧
    (∀ i, L.d i = Fintype.card U) ∧
    (∀ u, ∑ i, L.R u i = 3) ∧
    Fintype.card U + Fintype.card W + 6 ≤ budget ∧
    ∀ m, Achieves L m ↔ T m

theorem compile (hs : 0 < s.length) :
    Represents (fun m => ∃ x, Valid s m x) (66 * s.length + 6) := by
  obtain ⟨F,hf⟩ := make_plan s
  have h₁ : Fintype.card (Row (Occ s)) = 9 * Fintype.card (Occ s) := by
    simp only [Row,Tag,Hue,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    ring
  have h₂ : Fintype.card (Col (Occ s) (Fin s.length)) =
      12 * Fintype.card (Occ s) + 3 * s.length := by
    simp only [Col,Tag,Hue,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    ring
  have h := card_occ s
  refine ⟨_,_,inferInstance,inferInstance,F.network,F.unit,F.balanced,by omega,
    fun _ => rfl,fun u => ?_,by omega,fun m => (F.achieves_iff m).trans (hf m)⟩
  simp [Plan.network,Wiring.net,Hue]

end
end FullCuts
