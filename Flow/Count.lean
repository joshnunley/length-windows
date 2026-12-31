import Flow.Carries

/-! Counting networks of bounded pathwidth. Vertices are ordered by the first bag that
contains them and get colors that separate vertices sharing a bag. Every nonterminal vertex
is then described by its color and by the colors of at most six earlier neighbours. -/

namespace FullCuts
open Finset Function
noncomputable section
open scoped Classical

/-- The vertices in an order in which every vertex shares its first bag with few earlier
ones, among them all its earlier neighbours. -/
theorem PathwidthLE.order {X : Type} [Fintype X] {G : SimpleGraph X} {w n : ℕ}
    (h : PathwidthLE G w) (hn : Fintype.card X = n) :
    ∃ (e : Fin n ≃ X) (S : Fin n → Fin n → Prop),
      (∀ u v, u < v → G.Adj (e u) (e v) → S u v) ∧
      (∀ u v x, u < v → v < x → S u x → S u v) ∧
      ∀ v, (univ.filter fun u => u < v ∧ S u v).card ≤ w := by
  obtain ⟨N,bag,h₁,h₂,h₃,h₄⟩ := h
  have hf (v : X) : ∃ i, v ∈ bag i ∧ ∀ j, v ∈ bag j → i ≤ j := by
    obtain ⟨i,hi,h⟩ := (univ.filter fun i => v ∈ bag i).exists_minimal
      ⟨_,mem_filter.mpr ⟨mem_univ _,(h₁ v).choose_spec⟩⟩
    refine ⟨i,(mem_filter.mp hi).2,fun j hj => ?_⟩
    exact (le_total i j).elim id fun hij => h (mem_filter.mpr ⟨mem_univ _,hj⟩) hij
  choose f hf hm using hf
  let e₀ : Fin n ≃ X := (Fintype.equivFinOfCardEq hn).symm
  let σ := Tuple.sort (f ∘ e₀)
  have hσ : Monotone (f ∘ e₀ ∘ σ) := Tuple.monotone_sort (f ∘ e₀)
  let e : Fin n ≃ X := σ.trans e₀
  have he {u v : Fin n} (h : u ≤ v) : f (e u) ≤ f (e v) := hσ h
  refine ⟨e,fun u v => e u ∈ bag (f (e v)),fun u v huv ha => ?_,fun u v x huv hvx hu => ?_,
    fun v => ?_⟩
  · obtain ⟨i,hu,hv⟩ := h₂ _ _ ha
    exact h₃ _ _ _ (he huv.le) (hm _ _ hv) _ (hf _) hu
  · exact h₃ _ _ _ (he huv.le) (he hvx.le) _ (hf _) hu
  have h := h₄ (f (e v))
  have hs : insert (e v) ((univ.filter fun u => u < v ∧ e u ∈ bag (f (e v))).image e) ⊆
      bag (f (e v)) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hf _
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hu).2.2
  have hc := card_le_card hs
  rw [card_insert_of_notMem,card_image_of_injective _ e.injective] at hc
  · exact le_trans (le_of_eq (congrArg card (by ext; simp)))
      (Nat.le_of_succ_le_succ (hc.trans h))
  rintro hx
  obtain ⟨u,hu,he⟩ := mem_image.mp hx
  exact absurd (e.injective he) (mem_filter.mp hu).2.1.ne

/-- Greedy coloring along an order. -/
theorem greedy {n q : ℕ} (S : Fin n → Fin n → Prop) (hq : 0 < q)
    (h : ∀ v, (univ.filter fun u => u < v ∧ S u v).card < q) :
    ∃ c : Fin n → Fin q, ∀ u v, u < v → S u v → c u ≠ c v := by
  have key (k : ℕ) : ∃ c : Fin n → Fin q, ∀ u v : Fin n, v < k → u < v → S u v → c u ≠ c v := by
    induction k with
    | zero => exact ⟨fun _ => ⟨0,hq⟩,fun u v h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨c,hc⟩ := ih
      by_cases hk : k < n
      · let x : Fin n := ⟨k,hk⟩
        obtain ⟨a,ha⟩ : ∃ a, a ∉ (univ.filter fun u => u < x ∧ S u x).image c := by
          by_contra hh
          push Not at hh
          have h₁ := card_le_card (fun a _ => hh a : (univ : Finset (Fin q)) ⊆ _)
          rw [card_univ,Fintype.card_fin] at h₁
          exact absurd (h₁.trans card_image_le) (not_le.mpr (h x))
        refine ⟨update c x a,fun u v hv huv hs => ?_⟩
        by_cases hvx : v = x
        · subst hvx
          rw [update_self,update_of_ne huv.ne]
          rintro rfl
          exact ha (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,huv,hs⟩))
        have hv' : (v:ℕ) < k := by
          have : (v:ℕ) ≠ k := fun h => hvx (Fin.ext h)
          omega
        have hu' : u ≠ x := by
          rintro rfl
          exact absurd (Fin.lt_def.mp huv) (by simp only [x]; omega)
        rw [update_of_ne hvx,update_of_ne hu']
        exact hc u v hv' huv hs
      exact ⟨c,fun u v _ => hc u v (by have := v.isLt; omega)⟩
  obtain ⟨c,hc⟩ := key n
  exact ⟨c,fun u v => hc u v v.isLt⟩

/-- The six terminals. -/
abbrev Term := Hue ⊕ Hue

/-- Colors, colors of earlier neighbours, adjacency to terminals, the terminals, and the
demand. -/
abbrev Code (n q : ℕ) := (Fin n → Fin q × (Fin 6 → Option (Fin q)) × (Term → Bool)) ×
  (Term → Fin n) × Fin (n + 1)

section Decode
variable {n q : ℕ} (c : Code n q)

/-- `u` is the last vertex before `v` with one of the colors listed at `v`. -/
def Code.link (u v : Fin n) : Prop :=
  u < v ∧ (∃ j, (c.1 v).2.1 j = some (c.1 u).1) ∧ ∀ x, u < x → x < v → (c.1 x).1 ≠ (c.1 u).1

def Code.adj (u v : Fin n) : Prop :=
  (∃ i, c.2.1 i = v ∧ (c.1 u).2.2 i = true) ∨ (∃ i, c.2.1 i = u ∧ (c.1 v).2.2 i = true) ∨
    c.link u v ∨ c.link v u

/-- The set of lengths described by a code. -/
def Code.decode (m : ℕ) : Prop :=
  Feasible (fun u v => if c.adj u v then 1 else 0) (c.2.1 ∘ .inl) (c.2.1 ∘ .inr)
    (fun _ => c.2.2) m

end Decode

theorem list_six {T : Type} (P : Finset T) (h : P.card ≤ 6) :
    ∃ g : Fin 6 → Option T, ∀ u, u ∈ P ↔ ∃ j, g j = some u := by
  refine ⟨fun j => P.toList[(j:ℕ)]?,fun u => ?_⟩
  rw [← mem_toList,List.mem_iff_getElem?]
  constructor
  · rintro ⟨i,hi⟩
    have := (List.getElem?_eq_some_iff.mp hi).1
    rw [length_toList] at this
    exact ⟨⟨i,by omega⟩,hi⟩
  rintro ⟨j,hj⟩
  exact ⟨j,hj⟩

/-- Every network with a positive feasible length has a code. -/
theorem Carries.code {S : ℕ → Prop} {n w : ℕ} (h : Carries S n w) (hS : ∃ m, 0 < m ∧ S m) :
    ∃ c : Code n (min (w + 1) n), c.decode = S := by
  have hn := h.six_le
  obtain ⟨X,hX,G,s,t,d,hc,hi,hd,hdeg,hp,hf⟩ := h
  obtain ⟨e,R,h₁,h₂,h₃⟩ := hp.order hc
  have hq : 0 < min (w+1) n := by omega
  obtain ⟨col,hcol⟩ := greedy R hq fun v => by
    refine lt_min (Nat.lt_succ_of_le (h₃ v)) ?_
    calc _ ≤ (univ.erase v).card := card_le_card fun u hu =>
          mem_erase.mpr ⟨(mem_filter.mp hu).2.1.ne,mem_univ _⟩
      _ < n := by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega
  let τ : Term → X := Sum.elim s t
  let P (v : Fin n) : Finset (Fin n) :=
    if ∃ i, e v = τ i then ∅ else univ.filter fun u => u < v ∧ G.Adj (e u) (e v)
  have hP (v) : (P v).card ≤ 6 := by
    simp only [P]
    split_ifs with hv
    · simp
    push Not at hv
    refine le_trans ?_ (hdeg (e v) (fun i => hv (.inl i)) fun i => hv (.inr i))
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_le_card_of_injOn e (fun u hu => ?_) e.injective.injOn
    rw [mem_coe,SimpleGraph.mem_neighborFinset]
    exact (mem_filter.mp hu).2.2.symm
  choose g hg using fun v => list_six (P v) (hP v)
  have hdn : d ≤ n := by
    obtain ⟨m,hm,hSm⟩ := hS
    have h := ((hf m).mpr hSm).source_bound hm 0 fun h =>
      absurd (hi (show Sum.elim s t (.inr 0) = Sum.elim s t (.inl 0) from h)) (by simp)
    refine h.trans ?_
    calc _ ≤ ∑ _v : X, 1 := sum_le_sum fun v _ => by unfold unitCap; split_ifs <;> simp
      _ = n := by rw [sum_const,card_univ,hc,smul_eq_mul,mul_one]
  let c : Code n (min (w+1) n) := (fun v => (col v,fun j => (g v j).map col,
    fun i => decide (G.Adj (e v) (τ i))),fun i => e.symm (τ i),⟨d,by omega⟩)
  have link (u v) (h : c.link u v) : G.Adj (e u) (e v) := by
    obtain ⟨huv,⟨j,hj⟩,hl⟩ := h
    simp only [c] at hj hl
    obtain ⟨x,hx,hxu⟩ := Option.map_eq_some_iff.mp hj
    have hxP := (hg v x).mpr ⟨j,hx⟩
    simp only [P] at hxP
    split_ifs at hxP with hv
    · simp at hxP
    obtain ⟨-,hxv,ha⟩ := mem_filter.mp hxP
    rcases lt_trichotomy u x with h | rfl | h
    · exact absurd hxu (hl x h hxv)
    · exact ha
    exact absurd hxu (hcol x u h (h₂ _ _ _ h huv (h₁ _ _ hxv ha)))
  have back (u v) (huv : u < v) (ha : G.Adj (e u) (e v)) : c.adj u v := by
    by_cases hv : ∃ i, e v = τ i
    · obtain ⟨i,hi⟩ := hv
      refine Or.inl ⟨i,?_,?_⟩
      · simp only [c]
        rw [← hi,Equiv.symm_apply_apply]
      simp only [c,← hi,ha,decide_true]
    refine Or.inr (Or.inr (Or.inl ⟨huv,?_,fun x hux hxv => ?_⟩))
    · have hu : u ∈ P v := by
        simp only [P,hv,ite_false]
        exact mem_filter.mpr ⟨mem_univ _,huv,ha⟩
      obtain ⟨j,hj⟩ := (hg v u).mp hu
      exact ⟨j,by simp only [c,hj,Option.map_some]⟩
    exact (hcol u x hux (h₂ _ _ _ hux hxv (h₁ _ _ huv ha))).symm
  have symm (u v) (h : c.adj u v) : c.adj v u := by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    exact Or.inr (Or.inr (Or.inl h))
  have adj (u v) : c.adj u v ↔ G.Adj (e u) (e v) := by
    constructor
    · rintro (⟨i,hi,h⟩ | ⟨i,hi,h⟩ | h | h)
      · simp only [c] at hi h
        rw [← hi,Equiv.apply_symm_apply]
        exact of_decide_eq_true h
      · simp only [c] at hi h
        rw [← hi,Equiv.apply_symm_apply]
        exact (of_decide_eq_true h).symm
      · exact link _ _ h
      exact (link _ _ h).symm
    intro h
    rcases lt_trichotomy u v with huv | rfl | huv
    · exact back _ _ huv h
    · exact absurd h (G.irrefl)
    exact symm _ _ (back _ _ huv h.symm)
  refine ⟨c,funext fun m => propext ?_⟩
  rw [← hf m]
  refine Feasible.map_iff (c':=fun u v => if c.adj u v then 1 else 0) e.symm fun u v => ?_
  simp only [adj,Equiv.apply_symm_apply]
  rfl

theorem card_code (n q : ℕ) :
    Fintype.card (Code n q) = (q * ((q + 1) ^ 6 * 2 ^ 6)) ^ n * (n ^ 6 * (n + 1)) := by
  simp [Term,Hue]

/-- Many spectra force a large order. -/
theorem count_bound {T : Type} [Fintype T] {S : T → ℕ → Prop} (hS : Injective S) {n w : ℕ}
    (h : ∀ t, ∃ n' ≤ n, Carries (S t) n' w) (hp : ∀ t, ∃ m, 0 < m ∧ S t m) :
    Fintype.card T ≤ ((2 + min w n) ^ 7 * 2 ^ 14) ^ n := by
  choose k hk h using h
  choose c hc using fun t => (h t).code (hp t)
  let f (t : T) : Σ i : Fin (n+1), Code i (min (w+1) i) := ⟨⟨k t,Nat.lt_succ_of_le (hk t)⟩,c t⟩
  have hf : Injective f := by
    refine Injective.of_comp (f:=fun x : Σ i : Fin (n+1), Code i (min (w+1) i) => x.2.decode) ?_
    convert hS using 1
    exact funext hc
  refine (Fintype.card_le_of_injective f hf).trans ?_
  rw [Fintype.card_sigma]
  have hb (i : Fin (n+1)) : Fintype.card (Code i (min (w+1) i)) ≤
      ((2 + min w n) ^ 7 * 2 ^ 13) ^ n := by
    have hi : (i:ℕ) ≤ n := Nat.le_of_lt_succ i.isLt
    have hq : min (w+1) i + 1 ≤ 2 + min w n := by omega
    have h₁ : (i:ℕ) ^ 6 * (i + 1) ≤ (2 ^ 7) ^ (i:ℕ) := by
      have h : (i:ℕ) + 1 ≤ 2 ^ (i:ℕ) := Nat.lt_two_pow_self
      calc _ ≤ (2 ^ (i:ℕ)) ^ 6 * 2 ^ (i:ℕ) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 6) h
        _ = _ := by rw [← pow_succ,← pow_mul,← pow_mul,mul_comm]
    rw [card_code]
    calc _ ≤ ((2 + min w n) * ((2 + min w n) ^ 6 * 2 ^ 6)) ^ (i:ℕ) * (2 ^ 7) ^ (i:ℕ) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul (by omega)
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq 6))) _) h₁
      _ = ((2 + min w n) ^ 7 * 2 ^ 13) ^ (i:ℕ) := by rw [← mul_pow]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) hi
  refine (sum_le_card_nsmul _ _ _ fun i _ => hb i).trans ?_
  rw [card_univ,Fintype.card_fin,smul_eq_mul]
  calc _ ≤ 2 ^ n * ((2 + min w n) ^ 7 * 2 ^ 13) ^ n :=
        Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = _ := by rw [← mul_pow]; congr 1; ring

end
end FullCuts
