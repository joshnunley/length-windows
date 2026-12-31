import Mathlib

/-! Fixed-schedule protocols on an arbitrary undirected network, with the cut bound. -/

namespace FullCuts
open Finset Function
noncomputable section
open scoped Classical

variable {V V' I : Type}

/-- A finite schedule of directed edge uses. Slot `a` carries a symbol from an
alphabet of `size a` letters from `src a` to `dst a`. The schedule and the alphabet
sizes are fixed before the messages are chosen. A symbol depends only on the messages
held by its sender and on what the sender received in strictly earlier slots. -/
structure Protocol (P : I → Type) (s t : I → V) (n : ℕ) where
  src : Fin n → V
  dst : Fin n → V
  size : Fin n → ℕ
  run : (∀ i, P i) → ∀ a, Fin (size a)
  causal : ∀ p q a, (∀ i, s i = src a → p i = q i) →
    (∀ b < a, dst b = src a → run p b = run q b) → run p a = run q a
  dec : ∀ p q i, (∀ j, s j = t i → p j = q j) →
    (∀ b, dst b = t i → run p b = run q b) → p i = q i

/-- Slots using the undirected edge between `u` and `v`, in either direction. -/
def Protocol.uses {P : I → Type} {s t : I → V} {n : ℕ} (U : Protocol P s t n) (u v : V) :
    Finset (Fin n) :=
  univ.filter fun a => (U.src a = u ∧ U.dst a = v) ∨ (U.src a = v ∧ U.dst a = u)

/-- The product of all alphabet sizes on an edge, over both directions, is at most
two to the power of `m` times its capacity. Pairs that are not edges have capacity zero. -/
def Protocol.Fits {P : I → Type} {s t : I → V} {n : ℕ} (U : Protocol P s t n)
    (c : V → V → ℕ) (m : ℕ) : Prop :=
  ∀ u v, ∏ a ∈ U.uses u v, U.size a ≤ 2 ^ (m * c u v)

/-- The messages `P` can be delivered in `m` uses of the network with capacities `c`. -/
def Delivers (c : V → V → ℕ) (s t : I → V) (P : I → Type) (m : ℕ) : Prop :=
  ∃ n, ∃ U : Protocol P s t n, U.Fits c m

/-- Feasibility of block length `m` at integer demands `d`. -/
def Feasible (c : V → V → ℕ) (s t : I → V) (d : I → ℕ) (m : ℕ) : Prop :=
  Delivers c s t (fun i => Fin (2 ^ (m * d i))) m

/-- Unit capacities on the edges of a simple graph. -/
def unitCap (G : SimpleGraph V) (u v : V) : ℕ := if G.Adj u v then 1 else 0

/-! ### Relabelling the vertices -/

theorem Delivers.map {c : V → V → ℕ} {c' : V' → V' → ℕ} {s t : I → V} {P : I → Type} {m : ℕ}
    (e : V ≃ V') (hc : ∀ u v, c' (e u) (e v) = c u v) (h : Delivers c s t P m) :
    Delivers c' (e ∘ s) (e ∘ t) P m := by
  obtain ⟨n,U,hU⟩ := h
  refine ⟨n,⟨e ∘ U.src,e ∘ U.dst,U.size,U.run,?_,?_⟩,?_⟩
  · intro p q a h₁ h₂
    exact U.causal p q a (fun i hi => h₁ i (congrArg e hi))
      (fun b hb hd => h₂ b hb (congrArg e hd))
  · intro p q i h₁ h₂
    exact U.dec p q i (fun j hj => h₁ j (congrArg e hj)) (fun b hd => h₂ b (congrArg e hd))
  intro u v
  obtain ⟨u,rfl⟩ := e.surjective u
  obtain ⟨v,rfl⟩ := e.surjective v
  rw [hc]
  refine le_trans (le_of_eq ?_) (hU u v)
  refine prod_congr ?_ fun _ _ => rfl
  ext a
  simp [Protocol.uses]

theorem Feasible.map_iff {c : V → V → ℕ} {c' : V' → V' → ℕ} {s t : I → V} {d : I → ℕ} {m : ℕ}
    (e : V ≃ V') (hc : ∀ u v, c' (e u) (e v) = c u v) :
    Feasible c' (e ∘ s) (e ∘ t) d m ↔ Feasible c s t d m := by
  constructor
  · intro h
    have h' := Delivers.map (c':=c) e.symm (fun u v => by rw [← hc]; simp) h
    have hs : (e.symm ∘ e ∘ s) = s := by ext i; simp
    have ht : (e.symm ∘ e ∘ t) = t := by ext i; simp
    rwa [hs,ht] at h'
  exact Delivers.map e hc

/-! ### The cut bound -/

section Cut
variable {P : I → Type} {s t : I → V} {n : ℕ} (U : Protocol P s t n)

/-- Fix the messages that do not start inside `A`. What crosses from `A` to its complement
then determines everything received outside. -/
theorem Protocol.outside (A : Set V) (p q : ∀ i, P i) (h₀ : ∀ i, s i ∉ A → p i = q i)
    (h : ∀ a, U.src a ∈ A → U.dst a ∉ A → U.run p a = U.run q a) :
    ∀ a, U.dst a ∉ A → U.run p a = U.run q a := by
  intro a
  induction a using Fin.strong_induction_on with
  | _ a ih =>
    intro ha
    by_cases hs : U.src a ∈ A
    · exact h a hs ha
    exact U.causal p q a (fun i hi => h₀ i (hi ▸ hs)) fun b hb hd => ih b hb (hd ▸ hs)

/-- The product of the message counts over the pairs separated by a vertex set is at
most the alphabet product of the slots leaving that set. -/
theorem Protocol.cut_size [Fintype I] [∀ i, Fintype (P i)] (o : ∀ i, P i) (A : Set V)
    (K : Finset I) (hs : ∀ i ∈ K, s i ∈ A) (ht : ∀ i ∈ K, t i ∉ A) :
    ∏ i ∈ K, Fintype.card (P i) ≤
      ∏ a with U.src a ∈ A ∧ U.dst a ∉ A, U.size a := by
  let D : Finset (Fin n) := univ.filter fun a => U.src a ∈ A ∧ U.dst a ∉ A
  let fill (p : ∀ i : K, P i) : ∀ i, P i := fun i => if h : i ∈ K then p ⟨i,h⟩ else o i
  let f (p : ∀ i : K, P i) : ∀ a : D, Fin (U.size a) := fun a => U.run (fill p) a
  have hf : Injective f := by
    intro p q h
    have ho : ∀ a, U.dst a ∉ A → U.run (fill p) a = U.run (fill q) a := by
      refine U.outside A _ _ (fun i hi => ?_) fun a h₁ h₂ => ?_
      · have : i ∉ K := fun hk => hi (hs i hk)
        simp [fill,this]
      exact congrFun h ⟨a,by simp [D,h₁,h₂]⟩
    funext ⟨i,hi⟩
    have hd := U.dec (fill p) (fill q) i (fun j hj => ?_) fun b hb => ho b (hb ▸ ht i hi)
    · simpa [fill,hi] using hd
    have : j ∉ K := fun hk => ht i hi (hj ▸ hs j hk)
    simp [fill,this]
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_pi,Fintype.card_pi] at hc
  simp only [Fintype.card_fin] at hc
  rw [prod_coe_sort D (fun a => U.size a)] at hc
  rwa [prod_coe_sort K (fun i => Fintype.card (P i))] at hc

/-- The cut bound with capacities: separated pairs share the capacity leaving the set. -/
theorem Protocol.cut_cap [Fintype V] [Fintype I] [∀ i, Fintype (P i)] (o : ∀ i, P i)
    {c : V → V → ℕ} {m : ℕ} (hU : U.Fits c m) (A : Finset V) (K : Finset I)
    (hs : ∀ i ∈ K, s i ∈ A) (ht : ∀ i ∈ K, t i ∉ A) :
    ∏ i ∈ K, Fintype.card (P i) ≤
      2 ^ (m * ∑ u ∈ A, ∑ v ∈ Aᶜ, c u v) := by
  refine (U.cut_size o (A : Set V) K (by simpa using hs) (by simpa using ht)).trans ?_
  have hp (a) : 0 < U.size a := Fin.pos (U.run o a)
  refine le_trans (le_of_eq (prod_congr (s₂:=(A ×ˢ Aᶜ).biUnion fun x =>
    univ.filter fun a => U.src a = x.1 ∧ U.dst a = x.2) (by ext a; simp) fun _ _ => rfl)) ?_
  rw [prod_biUnion]
  · rw [prod_product,mul_sum,← prod_pow_eq_pow_sum]
    refine prod_le_prod fun u hu => ?_
    rw [mul_sum,← prod_pow_eq_pow_sum]
    refine prod_le_prod fun v hv => ?_
    refine le_trans ?_ (hU u v)
    refine prod_le_prod_of_subset_of_one_le ?_ fun a _ _ => hp a
    intro a
    simp only [mem_filter,mem_univ,true_and,Protocol.uses]
    exact Or.inl
  intro x _ y _ hxy
  rw [Function.onFun,disjoint_left]
  intro a ha hb
  simp only [mem_filter,mem_univ,true_and] at ha hb
  exact hxy (Prod.ext (ha.1.symm.trans hb.1) (ha.2.symm.trans hb.2))

end Cut

theorem Feasible.cut [Fintype V] [Fintype I] {c : V → V → ℕ} {s t : I → V} {d : I → ℕ} {m : ℕ}
    (h : Feasible c s t d m) (hm : 0 < m) (A : Finset V) (K : Finset I)
    (hs : ∀ i ∈ K, s i ∈ A) (ht : ∀ i ∈ K, t i ∉ A) :
    ∑ i ∈ K, d i ≤ ∑ u ∈ A, ∑ v ∈ Aᶜ, c u v := by
  obtain ⟨n,U,hU⟩ := h
  have hc := U.cut_cap (fun i => ⟨0,by positivity⟩) hU A K hs ht
  simp only [Fintype.card_fin,prod_pow_eq_pow_sum,← mul_sum] at hc
  exact Nat.le_of_mul_le_mul_left ((Nat.pow_le_pow_iff_right (by decide)).mp hc) hm

/-- The demand of a pair is at most the capacity at its source. -/
theorem Feasible.source_bound [Fintype V] [Fintype I] {c : V → V → ℕ} {s t : I → V} {d : I → ℕ}
    {m : ℕ} (h : Feasible c s t d m) (hm : 0 < m) (i : I) (hi : t i ≠ s i) :
    d i ≤ ∑ v, c (s i) v := by
  have := h.cut hm {s i} {i} (by simp) (by simpa using hi)
  simp only [sum_singleton] at this
  exact this.trans (sum_le_sum_of_subset (subset_univ _))

/-- Length zero is always feasible. -/
theorem feasible_zero (c : V → V → ℕ) (s t : I → V) (d : I → ℕ) : Feasible c s t d 0 := by
  have h (p q : ∀ i, Fin (2 ^ (0 * d i))) : p = q := by
    funext i
    apply Fin.ext
    have h₁ := (p i).isLt
    have h₂ := (q i).isLt
    simp only [zero_mul,pow_zero,Nat.lt_one_iff] at h₁ h₂
    rw [h₁,h₂]
  refine ⟨0,⟨Fin.elim0,Fin.elim0,Fin.elim0,fun _ a => a.elim0,fun _ _ a => a.elim0,
    fun p q i _ _ => congrFun (h p q) i⟩,fun u v => ?_⟩
  simp [Protocol.uses]

/-! ### Rates -/

/-- Rate vectors dominated by what some finite block length delivers without error. -/
def RateRegion [Fintype I] (c : V → V → ℕ) (s t : I → V) : Set (I → ℝ) :=
  {x | ∃ (m : ℕ) (k : I → ℕ), 0 < m ∧ (∀ i, 0 < k i) ∧
    Delivers c s t (fun i => Fin (k i)) m ∧ ∀ i, x i ≤ Real.logb 2 (k i) / m}

/-- The cut bound holds on the closure of the zero-error rate region. -/
theorem closure_cut [Fintype V] [Fintype I] {c : V → V → ℕ} {s t : I → V} {x : I → ℝ}
    (h : x ∈ closure (RateRegion c s t)) (A : Finset V) (K : Finset I)
    (hs : ∀ i ∈ K, s i ∈ A) (ht : ∀ i ∈ K, t i ∉ A) :
    ∑ i ∈ K, x i ≤ ((∑ u ∈ A, ∑ v ∈ Aᶜ, c u v : ℕ) : ℝ) := by
  have hc : IsClosed {x : I → ℝ | ∑ i ∈ K, x i ≤ ((∑ u ∈ A, ∑ v ∈ Aᶜ, c u v : ℕ) : ℝ)} :=
    isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  refine (closure_minimal ?_ hc) h
  rintro y ⟨m,k,hm,hk,⟨n,U,hU⟩,hy⟩
  have hb := U.cut_cap (fun i => ⟨0,hk i⟩) hU A K hs ht
  simp only [Fintype.card_fin] at hb
  have hb' : ((∏ i ∈ K, k i : ℕ) : ℝ) ≤ (2:ℝ) ^ (m * ∑ u ∈ A, ∑ v ∈ Aᶜ, c u v) := by
    exact_mod_cast hb
  have hl := Real.logb_le_logb_of_le (b:=2) (by norm_num)
    (by exact_mod_cast prod_pos fun i _ => hk i) hb'
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at hl
  push_cast at hl
  rw [Real.logb_prod _ _ fun i _ => by exact_mod_cast (hk i).ne'] at hl
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  change ∑ i ∈ K, y i ≤ _
  calc
    _ ≤ ∑ i ∈ K, Real.logb 2 (k i) / m := sum_le_sum fun i _ => hy i
    _ = (∑ i ∈ K, Real.logb 2 (k i)) / m := by rw [sum_div]
    _ ≤ _ := by
      rw [div_le_iff₀ hm']
      push_cast
      linarith

end
end FullCuts
