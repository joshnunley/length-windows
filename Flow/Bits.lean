import Flow.Ballot

/-! Projected three-term formulas that check binary additions. -/

namespace FullCuts
open Finset Function
noncomputable section
open scoped Classical

variable {A B : Type}

theorem Satisfies.append {f g : Formula A} {w : A → Bool} :
    Satisfies (f ++ g) w ↔ Satisfies f w ∧ Satisfies g w := by
  simp only [Satisfies,List.mem_append,or_imp,forall_and]

/-- Rename the variables of a formula. -/
def Formula.map (e : A → B) (f : Formula A) : Formula B :=
  List.map (fun (c : Disj A) i => (e (c i).1,(c i).2)) f

theorem Satisfies.map {f : Formula A} {e : A → B} {w : B → Bool} :
    Satisfies (f.map e) w ↔ Satisfies f (w ∘ e) := by
  simp [Satisfies,Formula.map]

theorem Formula.length_map (e : A → B) (f : Formula A) : (f.map e).length = f.length :=
  List.length_map _

/-- `p` is the projection of a formula with at most `n` clauses. -/
def Projects (n : ℕ) (p : (A → Bool) → Prop) : Prop :=
  ∃ (T : Type) (f : Formula (A ⊕ T)), f.length ≤ n ∧
    ∀ x, p x ↔ ∃ y, Satisfies f (Sum.elim x y)

variable {n k : ℕ} {p q : (A → Bool) → Prop}

theorem Projects.congr (h : Projects n p) (e : ∀ x, p x ↔ q x) : Projects n q := by
  have : p = q := funext fun x => propext (e x)
  exact this ▸ h

theorem Projects.relax (h : Projects n p) (hk : n ≤ k) : Projects k p := by
  obtain ⟨T,f,hf,h⟩ := h
  exact ⟨T,f,hf.trans hk,h⟩

theorem Projects.both (hp : Projects n p) (hq : Projects k q) :
    Projects (n + k) fun x => p x ∧ q x := by
  obtain ⟨T,f,hf,hp⟩ := hp
  obtain ⟨U,g,hg,hq⟩ := hq
  refine ⟨T ⊕ U,f.map (Sum.map id .inl) ++ g.map (Sum.map id .inr),?_,fun x => ?_⟩
  · rw [List.length_append,Formula.length_map,Formula.length_map]
    exact Nat.add_le_add hf hg
  have h₁ (y : T ⊕ U → Bool) : Sum.elim x y ∘ Sum.map id .inl = Sum.elim x (y ∘ .inl) := by
    ext v; rcases v with v | v <;> rfl
  have h₂ (y : T ⊕ U → Bool) : Sum.elim x y ∘ Sum.map id .inr = Sum.elim x (y ∘ .inr) := by
    ext v; rcases v with v | v <;> rfl
  simp only [hp,hq,Satisfies.append,Satisfies.map,h₁,h₂]
  constructor
  · rintro ⟨⟨y,hy⟩,z,hz⟩
    exact ⟨Sum.elim y z,hy,hz⟩
  rintro ⟨y,h₁,h₂⟩
  exact ⟨⟨_,h₁⟩,_,h₂⟩

theorem Projects.rename (h : Projects n p) (e : A → B) : Projects n fun x => p (x ∘ e) := by
  obtain ⟨T,f,hf,h⟩ := h
  refine ⟨T,f.map (Sum.map e id),by rwa [Formula.length_map],fun x => ?_⟩
  have he (y : T → Bool) : Sum.elim x y ∘ Sum.map e id = Sum.elim (x ∘ e) y := by
    ext v; rcases v with v | v <;> rfl
  simp only [h,Satisfies.map,he]

theorem Projects.hide {r : (A ⊕ B → Bool) → Prop} (h : Projects n r) :
    Projects n fun x => ∃ y, r (Sum.elim x y) := by
  obtain ⟨T,f,hf,h⟩ := h
  refine ⟨B ⊕ T,f.map (Equiv.sumAssoc A B T),by rwa [Formula.length_map],fun x => ?_⟩
  have he (y : B ⊕ T → Bool) : Sum.elim x y ∘ Equiv.sumAssoc A B T =
      Sum.elim (Sum.elim x (y ∘ .inl)) (y ∘ .inr) := by
    ext v; rcases v with (v | v) | v <;> rfl
  simp only [h,Satisfies.map,he]
  constructor
  · rintro ⟨y,z,hz⟩
    exact ⟨Sum.elim y z,hz⟩
  rintro ⟨y,hy⟩
  exact ⟨_,_,hy⟩

theorem Projects.none : Projects 0 fun _ : A → Bool => True :=
  ⟨Empty,[],le_rfl,fun x => by simp [Satisfies]⟩

theorem Projects.all {I : Type} (s : Finset I) (c : ℕ) {p : I → (A → Bool) → Prop}
    (h : ∀ i ∈ s, Projects c (p i)) : Projects (s.card * c) fun x => ∀ i ∈ s, p i x := by
  induction s using Finset.induction_on with
  | empty => exact (Projects.none.congr fun x => by simp).relax (Nat.zero_le _)
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha,add_mul,one_mul,add_comm]
    exact ((h a (mem_insert_self _ _)).both (ih fun i hi => h i (mem_insert_of_mem hi))).congr
      fun x => by simp

/-- Any relation between three variables needs at most eight clauses. -/
theorem Projects.three (r : Bool → Bool → Bool → Prop) (a b c : A) :
    Projects 8 fun x => r (x a) (x b) (x c) := by
  let l : List (Bool × Bool × Bool) := (univ.filter fun v => ¬ r v.1 v.2.1 v.2.2).toList
  let g (v : Bool × Bool × Bool) : Disj (A ⊕ Empty) :=
    ![(.inl a,!v.1),(.inl b,!v.2.1),(.inl c,!v.2.2)]
  refine ⟨Empty,l.map g,?_,fun x => ?_⟩
  · rw [List.length_map,length_toList]
    exact (card_le_univ _).trans (by decide)
  have h : (∃ y : Empty → Bool, Satisfies (l.map g) (Sum.elim x y)) ↔
      ∀ v : Bool × Bool × Bool, ¬ r v.1 v.2.1 v.2.2 → (x a,x b,x c) ≠ v := by
    simp only [Satisfies,List.forall_mem_map,l,mem_toList,mem_filter,mem_univ,true_and,
      Fin.exists_fin_succ,g,Matrix.cons_val_zero,Matrix.cons_val_succ,Sum.elim_inl,
      IsEmpty.exists_iff,or_false,exists_const]
    refine forall_congr' fun v => imp_congr_right fun _ => ?_
    obtain ⟨u,v,w⟩ := v
    dsimp only
    cases x a <;> cases x b <;> cases x c <;> cases u <;> cases v <;> cases w <;> decide
  rw [h]
  constructor
  · rintro hr v hv rfl
    exact hv hr
  intro h
  by_contra hr
  exact h _ hr rfl

/-! ### Binary numbers -/

/-- The number with the given binary digits, least significant first. -/
def num : (L : ℕ) → (Fin L → Bool) → ℕ
  | 0, _ => 0
  | L + 1, x => 2 * num L (x ∘ Fin.succ) + (x 0).toNat

theorem num_lt (L : ℕ) (x : Fin L → Bool) : num L x < 2 ^ L := by
  induction L with
  | zero => simp [num]
  | succ L ih =>
    have := ih (x ∘ Fin.succ)
    have := Bool.toNat_le (x 0)
    rw [num,pow_succ]
    omega

theorem num_onto {L n : ℕ} (h : n < 2 ^ L) : ∃ x, num L x = n := by
  induction L generalizing n with
  | zero => exact ⟨Fin.elim0,by rw [num]; simp at h; exact h.symm⟩
  | succ L ih =>
    rw [pow_succ] at h
    obtain ⟨x,hx⟩ := ih (n:=n/2) (by omega)
    refine ⟨Fin.cons (decide (n % 2 = 1)) x,?_⟩
    have : (Fin.cons (decide (n % 2 = 1)) x : Fin (L+1) → Bool) ∘ Fin.succ = x := by
      ext i; simp
    rw [num,this,hx,Fin.cons_zero]
    by_cases h : n % 2 = 1 <;> simp [h] <;> omega

theorem num_injective (L : ℕ) : Injective (num L) := by
  induction L with
  | zero => exact fun _ _ _ => funext fun i => i.elim0
  | succ L ih =>
    intro x y h
    simp only [num] at h
    have h₁ : (x 0).toNat = (y 0).toNat := by
      have := Bool.toNat_le (x 0)
      have := Bool.toNat_le (y 0)
      omega
    have h₂ := ih (show num L (x ∘ Fin.succ) = num L (y ∘ Fin.succ) by omega)
    have h₀ : x 0 = y 0 := by
      cases hx : x 0 <;> cases hy : y 0 <;> simp [hx,hy] at h₁ ⊢
    funext i
    refine Fin.cases h₀ (fun i => congrFun h₂ i) i

theorem toNat_exact {p q : Bool} (h : p.toNat = q.toNat) : p = q := by
  cases p <;> cases q <;> simp at h ⊢

theorem adder (p q r : Bool) : p.toNat + q.toNat + r.toNat =
    2 * ((p && q) || (xor p q && r)).toNat + (xor (xor p q) r).toNat := by
  cases p <;> cases q <;> cases r <;> rfl

/-- A sum of two numbers and a carry, without overflow. -/
theorem projects_carry (L : ℕ) (a b c : Fin L → A) (d : A) :
    Projects (40 * L + 8) fun x => num L (x ∘ a) + num L (x ∘ b) + (x d).toNat = num L (x ∘ c) := by
  induction L generalizing A with
  | zero =>
    refine (Projects.three (fun u _ _ => u = false) d d d).congr fun x => ?_
    cases x d <;> simp [num]
  | succ L ih =>
    -- names for the partial sum bit, the two half carries, and the next carry
    let s : A ⊕ Fin 4 := .inr 0
    let u : A ⊕ Fin 4 := .inr 1
    let v : A ⊕ Fin 4 := .inr 2
    let e : A ⊕ Fin 4 := .inr 3
    have h₁ := Projects.three (fun x y z => z = xor x y) (.inl (a 0)) (.inl (b 0)) s
    have h₂ := Projects.three (fun x y z => z = (x && y)) (.inl (a 0)) (.inl (b 0)) u
    have h₃ := Projects.three (fun x y z => z = xor x y) s (.inl d) (.inl (c 0))
    have h₄ := Projects.three (fun x y z => z = (x && y)) s (.inl d) v
    have h₅ := Projects.three (fun x y z => z = (x || y)) u v e
    have h₆ := ih (fun i => (.inl (a i.succ) : A ⊕ Fin 4)) (fun i => .inl (b i.succ))
      (fun i => .inl (c i.succ)) e
    refine ((((((h₁.both h₂).both h₃).both h₄).both h₅).both h₆).hide.relax (by omega)).congr
      fun x => ?_
    have g (w : Fin L → A) (y : Fin 4 → Bool) :
        Sum.elim x y ∘ (fun i => (.inl (w i) : A ⊕ Fin 4)) = x ∘ w := rfl
    simp only [s,u,v,e,Sum.elim_inl,Sum.elim_inr,num,comp_apply,
      show ∀ y : Fin 4 → Bool, Sum.elim x y ∘ (fun i => (.inl (a i.succ) : A ⊕ Fin 4)) =
        (x ∘ a) ∘ Fin.succ from fun _ => rfl,
      show ∀ y : Fin 4 → Bool, Sum.elim x y ∘ (fun i => (.inl (b i.succ) : A ⊕ Fin 4)) =
        (x ∘ b) ∘ Fin.succ from fun _ => rfl,
      show ∀ y : Fin 4 → Bool, Sum.elim x y ∘ (fun i => (.inl (c i.succ) : A ⊕ Fin 4)) =
        (x ∘ c) ∘ Fin.succ from fun _ => rfl]
    generalize num L ((x ∘ a) ∘ Fin.succ) = na
    generalize num L ((x ∘ b) ∘ Fin.succ) = nb
    generalize num L ((x ∘ c) ∘ Fin.succ) = nc
    have hA := adder (x (a 0)) (x (b 0)) (x d)
    constructor
    · rintro ⟨y,⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩
      rw [h₅,h₂,h₄,h₁] at h₆
      rw [h₁] at h₃
      rw [h₃]
      omega
    intro h
    have hc : x (c 0) = xor (xor (x (a 0)) (x (b 0))) (x d) := by
      have h₁ := Bool.toNat_le (x (c 0))
      have h₂ := Bool.toNat_le (xor (xor (x (a 0)) (x (b 0))) (x d))
      exact toNat_exact (by omega)
    refine ⟨![xor (x (a 0)) (x (b 0)),x (a 0) && x (b 0),xor (x (a 0)) (x (b 0)) && x d,
      (x (a 0) && x (b 0)) || (xor (x (a 0)) (x (b 0)) && x d)],
      ⟨⟨⟨⟨rfl,rfl⟩,hc⟩,rfl⟩,rfl⟩,?_⟩
    rw [hc] at h
    simp only [Matrix.cons_val]
    omega

/-- A sum of two numbers without overflow. -/
theorem projects_add (L : ℕ) (a b c : Fin L → A) :
    Projects (40 * L + 16) fun x => num L (x ∘ a) + num L (x ∘ b) = num L (x ∘ c) := by
  have h₁ := projects_carry L (fun i => (.inl (a i) : A ⊕ Unit)) (fun i => .inl (b i))
    (fun i => .inl (c i)) (.inr ())
  have h₂ := Projects.three (fun u _ _ => u = false) (.inr () : A ⊕ Unit) (.inr ()) (.inr ())
  refine ((h₁.both h₂).hide.relax (by omega)).congr fun x => ?_
  simp only [Sum.elim_inr]
  constructor
  · rintro ⟨y,h,hy⟩
    rw [hy] at h
    exact h
  intro h
  exact ⟨fun _ => false,h,rfl⟩

theorem projects_zero (L : ℕ) (a : Fin L → A) :
    Projects (8 * L) fun x => num L (x ∘ a) = 0 := by
  have h := Projects.all (univ : Finset (Fin L)) 8 (p:=fun i x => x (a i) = false)
    fun i _ => Projects.three (fun u _ _ => u = false) (a i) (a i) (a i)
  rw [card_univ,Fintype.card_fin,mul_comm] at h
  refine h.congr fun x => ?_
  have hz : num L (fun _ => false) = 0 := by
    clear h
    induction L with
    | zero => rfl
    | succ L ih => simpa [num] using ih (fun i => a i.succ)
  constructor
  · intro h
    rw [show x ∘ a = fun _ => false from funext fun i => h i (mem_univ _),hz]
  intro h i _
  exact congrFun (num_injective L (h.trans hz.symm)) i

/-- A sum of many numbers without overflow. -/
theorem projects_sum {I : Type} (s : Finset I) (L : ℕ) (a : I → Fin L → A) (c : Fin L → A) :
    Projects ((s.card + 1) * (48 * L + 16)) fun x =>
      ∑ i ∈ s, num L (x ∘ a i) = num L (x ∘ c) := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    refine ((projects_zero L c).relax (by simp; omega)).congr fun x => ?_
    rw [sum_empty,eq_comm]
  | @insert i s hi ih =>
    have h₁ := ih (fun i j => (.inl (a i j) : A ⊕ Fin L)) (fun j => .inr j)
    have h₂ := projects_add L (fun j => (.inl (a i j) : A ⊕ Fin L)) (fun j => .inr j)
      (fun j => .inl (c j))
    rw [card_insert_of_notMem hi]
    refine ((h₁.both h₂).hide.relax (by
      rw [add_mul (s.card+1) 1]; omega)).congr fun x => ?_
    rw [sum_insert hi]
    have e₁ (y : Fin L → Bool) : Sum.elim x y ∘ (fun j => (.inr j : A ⊕ Fin L)) = y := rfl
    have e₂ (y : Fin L → Bool) (w : Fin L → A) :
        Sum.elim x y ∘ (fun j => (.inl (w j) : A ⊕ Fin L)) = x ∘ w := rfl
    simp only [e₁,e₂]
    constructor
    · rintro ⟨y,h₁,h₂⟩
      rw [h₁,h₂]
    intro h
    have hl : ∑ i ∈ s, num L (x ∘ a i) < 2 ^ L :=
      lt_of_le_of_lt (by omega) (num_lt L (x ∘ c))
    obtain ⟨y,hy⟩ := num_onto hl
    exact ⟨y,hy.symm,by rw [hy,h]⟩

end
end FullCuts
