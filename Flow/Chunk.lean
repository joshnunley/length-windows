import Flow.Program
import Flow.Pairing

/-! One chunk of the dense construction. Blocks with the same residue pattern share their
residue counts, and the running sums use a linear number of additions. -/

namespace FullCuts
open Finset Function
noncomputable section
open scoped Classical

variable {A : Type}

/-- A sum over a finite set costs two rows per term. -/
theorem build_total_sum {I : Type} (s : Finset I) (v : I → A) (b : A) :
    Built (2 + 2 * s.card) (fun m x => x b = ∑ i ∈ s, x (v i) ∧ x b ≤ m) := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    refine ((build_zero b).relax (by simp)).congr fun m x => ?_
    simp only [sum_empty]; omega
  | @insert a s ha ih =>
    let c : A ⊕ Unit := .inr ()
    have h := (ih (Sum.inl ∘ v) c).both (build_sum (.inl (v a)) c (.inl b))
    refine ((Built.hide h).relax (by rw [card_insert_of_notMem ha]; omega)).congr fun m x => ?_
    simp only [comp_apply,c,Sum.elim_inl,Sum.elim_inr,sum_insert ha]
    constructor
    · rintro ⟨y,h₁,h₂⟩; omega
    intro h₁
    exact ⟨fun _ => ∑ i ∈ s, x (v i),by dsimp only; omega⟩

/-- The total and the index-weighted total of `K` counts, in `4K + 4` rows. -/
theorem build_ramp (K : ℕ) (v : ℕ → A) (s b : A) :
    Built (4 * K + 4) (fun m x => (x s = ∑ i ∈ range K, x (v i) ∧ x s ≤ m) ∧
      x b = ∑ i ∈ range K, i * x (v i) ∧ x b ≤ m) := by
  induction K generalizing A with
  | zero =>
    refine ((build_zero s).both (build_zero b)).congr fun m x => ?_
    simp only [range_zero,sum_empty]; omega
  | succ K ih =>
    let s' : A ⊕ Bool := .inr false
    let b' : A ⊕ Bool := .inr true
    have h := ((ih (fun i => .inl (v (i+1))) s' b').both (build_sum s' (.inl (v 0)) (.inl s))).both
      (build_sum b' s' (.inl b))
    refine ((Built.hide h).relax (by omega)).congr fun m x => ?_
    simp only [s',b',Sum.elim_inl,Sum.elim_inr,sum_range_succ',zero_mul,add_zero,add_mul,one_mul,
      sum_add_distrib]
    constructor
    · rintro ⟨y,⟨⟨⟨h₁,h₂⟩,h₃,h₄⟩,h₅,h₆⟩,h₇,h₈⟩; omega
    rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    refine ⟨fun c => if c then ∑ i ∈ range K, i * x (v (i+1)) else ∑ i ∈ range K, x (v (i+1)),?_⟩
    simp only [ite_true,Bool.false_eq_true,ite_false,true_and]
    omega

/-! ### Pairing within patterns -/

section Pairing
variable {K b : ℕ}

/-- The residues allowed in block `i`. -/
def pattern (allow : Fin K → Fin b → Prop) (i : Fin K) : Finset (Fin b) := univ.filter (allow i)

/-- Terms with allowed block and residue, with their number and their total offset. -/
def ChunkSum (w : ℕ) (allow : Fin K → Fin b → Prop) (N S : ℕ) : Prop :=
  ∃ n : Fin K → Fin b → ℕ, (∀ i r, ¬ allow i r → n i r = 0) ∧
    N = ∑ i, ∑ r, n i r ∧ S = ∑ i, ∑ r, (w * i + r) * n i r

theorem chunk_iff (w : ℕ) (allow : Fin K → Fin b → Prop) (N S : ℕ) :
    ChunkSum w allow N S ↔ ∃ (a : Fin K → ℕ) (c : Finset (Fin b) → Fin b → ℕ),
      (∀ p, ∑ i with pattern allow i = p, a i = ∑ r ∈ p, c p r) ∧
      N = ∑ i, a i ∧ S = w * ∑ i : Fin K, i * a i +
        ∑ p : Finset (Fin b), ∑ r ∈ p, (r:ℕ) * c p r := by
  have mem (i r) : r ∈ pattern allow i ↔ allow i r := by simp [pattern]
  have split (n : Fin K → Fin b → ℕ) (hn : ∀ i r, ¬ allow i r → n i r = 0)
      (a : Fin K → ℕ) (c : Finset (Fin b) → Fin b → ℕ) (ha : ∀ i, a i = ∑ r, n i r)
      (hc : ∀ p, ∀ r ∈ p, c p r = ∑ i with pattern allow i = p, n i r) :
      ∑ i, ∑ r, (w * i + r) * n i r =
        w * ∑ i : Fin K, i * a i + ∑ p : Finset (Fin b), ∑ r ∈ p, (r:ℕ) * c p r := by
    have h₁ : ∑ p : Finset (Fin b), ∑ r ∈ p, (r:ℕ) * c p r = ∑ i, ∑ r : Fin b, (r:ℕ) * n i r := by
      rw [← sum_fiberwise univ (pattern allow) (fun i => ∑ r : Fin b, (r:ℕ) * n i r)]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm,← sum_subset (subset_univ p)]
      · refine sum_congr rfl fun r hr => ?_
        rw [hc p r hr,mul_sum]
      intro r _ hr
      refine sum_eq_zero fun i hi => ?_
      rw [hn i r,mul_zero]
      rw [← mem,(mem_filter.mp hi).2]
      exact hr
    rw [h₁,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [ha,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    ring
  constructor
  · rintro ⟨n,hn,hN,hS⟩
    refine ⟨fun i => ∑ r, n i r,fun p r => ∑ i with pattern allow i = p, n i r,fun p => ?_,hN,
      hS.trans (split n hn _ _ (fun _ => rfl) fun _ _ _ => rfl)⟩
    rw [sum_comm,← sum_subset (subset_univ p)]
    intro r _ hr
    refine sum_eq_zero fun i hi => hn i r ?_
    rw [← mem,(mem_filter.mp hi).2]
    exact hr
  rintro ⟨a,c,h,hN,hS⟩
  have key (p : Finset (Fin b)) := match_counts (I:={i // pattern allow i = p}) (J:={r // r ∈ p})
    (fun i => a i) (fun r => c p r) (by
      rw [← sum_subtype (univ.filter fun i => pattern allow i = p) (by simp) a,h,
        ← sum_subtype p (fun _ => Iff.rfl) (c p)])
  choose x hx hy using key
  let n : Fin K → Fin b → ℕ := fun i r =>
    if h : r ∈ pattern allow i then x (pattern allow i) ⟨i,rfl⟩ ⟨r,h⟩ else 0
  have hn (i r) (h : ¬ allow i r) : n i r = 0 := by
    have : r ∉ pattern allow i := by rwa [mem]
    simp only [n,this,dite_false]
  have hnx (p) (i : {i // pattern allow i = p}) (r : {r // r ∈ p}) : n i r = x p i r := by
    obtain ⟨i,rfl⟩ := i
    simp only [n,r.2,dite_true]
  have ha (i) : a i = ∑ r, n i r := by
    rw [← sum_subset (subset_univ (pattern allow i)),
      sum_subtype (pattern allow i) (fun _ => Iff.rfl) (n i)]
    · rw [← hx (pattern allow i) ⟨i,rfl⟩]
      exact sum_congr rfl fun r _ => (hnx _ ⟨i,rfl⟩ r).symm
    intro r _ hr
    exact hn i r (by rwa [← mem])
  have hc (p) (r) (hr : r ∈ p) : c p r = ∑ i with pattern allow i = p, n i r := by
    rw [sum_subtype (univ.filter fun i => pattern allow i = p) (p:=fun i => pattern allow i = p)
      (by simp) (fun i => n i r),← hy p ⟨r,hr⟩]
    exact sum_congr rfl fun i _ => (hnx p i ⟨r,hr⟩).symm
  refine ⟨n,hn,hN.trans (sum_congr rfl fun i _ => ha i),?_⟩
  rw [split n hn a c ha hc]
  exact hS

end Pairing

/-! ### Rows for a chunk -/

/-- Rows spent on the residue patterns of a chunk with residues below `b`. -/
def patternRows (b : ℕ) := ∑ p : Finset (Fin b), (4 + 2 * p.card) +
  (2 + ∑ p : Finset (Fin b), ∑ r ∈ p, (cost r + 2))

def chunkRows (K b : ℕ) := 6 * K + patternRows b + cost b + 14

/-- Registers: number of terms so far, weighted number of terms, and total offset. -/
abbrev Reg := Fin 3

/-- What one chunk does to the registers. -/
def ChunkStep {K b : ℕ} (allow : Fin K → Fin b → Prop) (m : ℕ) (x y : Reg → ℕ) : Prop :=
  ∃ N S, ChunkSum b allow N S ∧ y 0 = x 0 + N ∧ y 1 = x 1 + x 0 ∧ y 2 = x 2 + S ∧
    y 0 ≤ m ∧ y 1 ≤ m ∧ y 2 ≤ m

/-- Hidden names of a chunk: block counts, residue counts, pattern totals, and five sums. -/
abbrev Inner (b : ℕ) := ℕ ⊕ (Finset (Fin b) × Fin b) ⊕ Finset (Fin b) ⊕ Fin 6

theorem build_patterns {K b : ℕ} (allow : Fin K → Fin b → Prop) (a : ℕ → A)
    (c : Finset (Fin b) → Fin b → A) (t : Finset (Fin b) → A) :
    Built (2 * K + ∑ p : Finset (Fin b), (4 + 2 * p.card)) (fun m x => ∀ p,
      (x (t p) = ∑ i : Fin K with pattern allow i = p, x (a i) ∧ x (t p) ≤ m) ∧
      (x (t p) = ∑ r ∈ p, x (c p r) ∧ x (t p) ≤ m)) := by
  have h := Built.all (univ : Finset (Finset (Fin b))) _ fun p _ =>
    (build_total_sum (univ.filter fun i : Fin K => pattern allow i = p) (fun i => a i) (t p)).both
      (build_total_sum p (c p) (t p))
  refine (h.relax (le_of_eq ?_)).congr fun m x => by simp
  have hK : ∑ p : Finset (Fin b), (univ.filter fun i : Fin K => pattern allow i = p).card = K := by
    rw [← card_eq_sum_card_fiberwise (fun _ _ => mem_coe.mpr (mem_univ _)),card_univ,
      Fintype.card_fin]
  calc _ = ∑ p : Finset (Fin b), (2 * (univ.filter fun i : Fin K => pattern allow i = p).card +
      (4 + 2 * p.card)) := sum_congr rfl fun p _ => by ring
    _ = _ := by rw [sum_add_distrib,← mul_sum,hK]

theorem build_chunk {K b : ℕ} (hb : 0 < b) (allow : Fin K → Fin b → Prop) :
    Built (chunkRows K b) (fun m (x : Reg ⊕ Reg → ℕ) =>
      ChunkStep allow m (fun i => x (.inl i)) fun i => x (.inr i)) := by
  let a : ℕ → (Reg ⊕ Reg) ⊕ Inner b := fun i => .inr (.inl i)
  let c : Finset (Fin b) → Fin b → (Reg ⊕ Reg) ⊕ Inner b := fun p r => .inr (.inr (.inl (p,r)))
  let t : Finset (Fin b) → (Reg ⊕ Reg) ⊕ Inner b := fun p => .inr (.inr (.inr (.inl p)))
  let u : Fin 6 → (Reg ⊕ Reg) ⊕ Inner b := fun i => .inr (.inr (.inr (.inr i)))
  let v : Finset (Fin b) × Fin b → (Reg ⊕ Reg) ⊕ Inner b := fun q => c q.1 q.2
  have h₁ := build_patterns allow a c t
  have h₂ := build_ramp K a (u 0) (u 1)
  have h₃ := build_dot (fun q : Finset (Fin b) × Fin b => (q.2:ℕ))
    (univ.filter fun q : Finset (Fin b) × Fin b => q.2 ∈ q.1) v (u 2)
  have h₄ := build_mul b (u 1) (u 3)
  have h₅ := build_sum (u 3) (u 2) (u 4)
  have h₆ := (build_sum (.inl (.inl 0)) (u 0) (.inl (.inr 0))).both
    ((build_sum (.inl (.inl 1)) (.inl (.inl 0)) (.inl (.inr 1))).both
      (build_sum (.inl (.inl 2)) (u 4) (.inl (.inr 2))))
  have hdot (f : Finset (Fin b) × Fin b → ℕ) :
      ∑ q with q.2 ∈ q.1, f q = ∑ p, ∑ r ∈ p, f (p,r) := by
    rw [sum_filter,Fintype.sum_prod_type]
    exact sum_congr rfl fun p _ => by rw [← sum_filter]; simp
  rw [hdot] at h₃
  refine ((Built.hide ((((h₁.both h₂).both h₃).both h₄).both (h₅.both h₆))).relax ?_).congr
    fun m x => ?_
  · unfold chunkRows patternRows; dsimp only; omega
  simp only [hdot,a,c,t,u,v,Sum.elim_inl,Sum.elim_inr,sum_range]
  unfold ChunkStep
  simp only [chunk_iff]
  constructor
  · rintro ⟨z,⟨⟨⟨h₁,h₂,h₃⟩,h₄,-⟩,h₅,-⟩,⟨h₆,-⟩,⟨h₇,h₈⟩,⟨h₉,h₁₀⟩,h₁₁,h₁₂⟩
    refine ⟨_,_,⟨fun i => z (.inl i),fun p r => z (.inr (.inl (p,r))),
      fun p => (h₁ p).1.1.symm.trans (h₁ p).2.1,rfl,rfl⟩,?_,h₉,?_,h₈,h₁₀,h₁₂⟩
    · rw [h₇,h₂.1]
    rw [h₁₁,h₆,h₅,h₄,h₃.1]
    simp only [mul_comm]
  rintro ⟨N,S,⟨a,c,h,hN,hS⟩,h₁,h₂,h₃,h₄,h₅,h₆⟩
  let a' : ℕ → ℕ := fun i => if h : i < K then a ⟨i,h⟩ else 0
  have ha (i : Fin K) : a' i = a i := by simp only [a',i.2,dite_true]
  have hs (p) : ∑ i with pattern allow i = p, a i ≤ N :=
    hN ▸ sum_le_sum_of_subset (filter_subset _ _)
  have hT : ∑ i : Fin K, i * a i ≤ b * ∑ i : Fin K, i * a i := Nat.le_mul_of_pos_left _ hb
  refine ⟨Sum.elim a' (Sum.elim (fun q => c q.1 q.2) (Sum.elim
    (fun p => ∑ i with pattern allow i = p, a i)
    ![N,∑ i : Fin K, i * a i,∑ p : Finset (Fin b), ∑ r ∈ p, (r:ℕ) * c p r,
      b * ∑ i : Fin K, i * a i,S,0])),?_⟩
  simp only [Sum.elim_inl,Sum.elim_inr,ha,Matrix.cons_val]
  have hc : ∑ p : Finset (Fin b), ∑ r ∈ p, c p r * (r:ℕ) =
      ∑ p : Finset (Fin b), ∑ r ∈ p, (r:ℕ) * c p r := by simp only [mul_comm]
  rw [hc]
  generalize b * ∑ i : Fin K, (i:ℕ) * a i = T at *
  refine ⟨⟨⟨⟨fun p => ?_,?_⟩,?_⟩,?_⟩,?_,?_,?_,?_⟩
  · have := hs p
    have := h p
    refine ⟨⟨trivial,?_⟩,?_,?_⟩ <;> omega
  all_goals ((try simp only [true_and]); omega)

theorem chunk_step {K b : ℕ} (hb : 0 < b) (allow : Fin K → Fin b → Prop) :
    Step (chunkRows K b) (6 + 3 * chunkRows K b) (ChunkStep allow) :=
  (build_chunk hb allow).step

end
end FullCuts
