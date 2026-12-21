import Flow.Clauses

/-! Building systems by conjunction, renaming and existential quantification. -/

namespace FullCuts
open Finset Function
noncomputable section

variable {A B : Type} {m n k : ℕ} {p q : ℕ → (A → ℕ) → Prop}

@[simp] theorem valid_map {s : System A} {f : A → B} {x : B → ℕ} :
    Valid (s.map (Clause.map f)) m x ↔ Valid s m (x ∘ f) := by
  simp [Valid]

@[simp] theorem valid_append {s t : System A} {x : A → ℕ} :
    Valid (s ++ t) m x ↔ Valid s m x ∧ Valid t m x := by simp [Valid,or_imp,forall_and]

/-- A system with freely chosen auxiliary values. -/
def Built (n : ℕ) (p : ℕ → (A → ℕ) → Prop) : Prop :=
  ∃ (T : Type) (s : System (A ⊕ T)), s.length ≤ n ∧
    ∀ m x, p m x ↔ ∃ y, Valid s m (Sum.elim x y)

theorem Built.congr (hp : Built n p) (h : ∀ m x, p m x ↔ q m x) : Built n q := by
  have e : p = q := funext fun m => funext fun x => propext (h m x)
  exact e ▸ hp

theorem Built.relax (hp : Built n p) (h : n ≤ k) : Built k p := by
  obtain ⟨T,s,hs,hp'⟩ := hp
  exact ⟨T,s,hs.trans h,hp'⟩

theorem Built.atom (c : Clause A) : Built 1 (fun m x => c.run x = m) := by
  refine ⟨Unit,[c.map Sum.inl],le_refl _,fun m x => ?_⟩
  simp [Valid]

theorem Built.both (hp : Built n p) (hq : Built k q) :
    Built (n+k) (fun m x => p m x ∧ q m x) := by
  obtain ⟨T,s,hs,hp'⟩ := hp
  obtain ⟨U,t,ht,hq'⟩ := hq
  let a : A ⊕ T → A ⊕ T ⊕ U := Sum.map id Sum.inl
  let b : A ⊕ U → A ⊕ T ⊕ U := Sum.map id Sum.inr
  refine ⟨T ⊕ U, s.map (Clause.map a) ++ t.map (Clause.map b),
    by simpa using Nat.add_le_add hs ht, fun m x => ?_⟩
  have ea (y : T ⊕ U → ℕ) : Sum.elim x y ∘ a = Sum.elim x (y ∘ Sum.inl) := by
    ext v; cases v <;> rfl
  have eb (y : T ⊕ U → ℕ) : Sum.elim x y ∘ b = Sum.elim x (y ∘ Sum.inr) := by
    ext v; cases v <;> rfl
  simp only [hp',hq',valid_append,valid_map,ea,eb]
  constructor
  · rintro ⟨⟨y,hy⟩,⟨z,hz⟩⟩
    exact ⟨Sum.elim y z,hy,hz⟩
  rintro ⟨y,hy,hz⟩
  exact ⟨⟨_,hy⟩,⟨_,hz⟩⟩

theorem Built.rename (hp : Built n p) (f : A → B) :
    Built n (fun m x => p m (x ∘ f)) := by
  obtain ⟨T,s,hs,hp'⟩ := hp
  let e : A ⊕ T → B ⊕ T := Sum.map f id
  refine ⟨T,s.map (Clause.map e),by simpa,fun m x => ?_⟩
  have he (y : T → ℕ) : Sum.elim x y ∘ e = Sum.elim (x ∘ f) y := by
    ext v; cases v <;> rfl
  simp only [hp',valid_map,he]

theorem Built.hide {r : ℕ → (A ⊕ B → ℕ) → Prop} (hp : Built n r) :
    Built n (fun m x => ∃ z : B → ℕ, r m (Sum.elim x z)) := by
  obtain ⟨T,s,hs,hp'⟩ := hp
  let e := Equiv.sumAssoc A B T
  refine ⟨B ⊕ T,s.map (Clause.map e),by simpa,fun m x => ?_⟩
  have he (y : B ⊕ T → ℕ) :
      Sum.elim x y ∘ e = Sum.elim (Sum.elim x (y ∘ Sum.inl)) (y ∘ Sum.inr) := by
    funext v;rcases v with (a|b)|t <;> rfl
  simp only [hp',valid_map,he]
  constructor
  · rintro ⟨y,z,h⟩
    exact ⟨Sum.elim y z,h⟩
  rintro ⟨y,h⟩
  exact ⟨_,_,h⟩


theorem Built.graph (hp : Built n p) : Represents (fun m => ∃ x, p m x) (66 * (n+1) + 6) := by
  obtain ⟨T,s,hs,hp'⟩ := hp
  let f : (A ⊕ T) → (A ⊕ T) ⊕ Bool := Sum.inl
  let d : Clause ((A ⊕ T) ⊕ Bool) := .two (.inr true) (.inr false)
  let t := s.map (Clause.map f) ++ [d]
  obtain ⟨U,W,hU,hW,L,h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := compile t (by simp [t])
  have hlen : t.length = s.length + 1 := by simp [t]
  refine ⟨U,W,hU,hW,L,h₀,h₁,h₂,h₃,h₄,by omega,fun m => (h₆ m).trans ?_⟩
  simp only [t,hp',valid_append,valid_map]
  constructor
  · rintro ⟨y,hy,_⟩
    refine ⟨y ∘ f ∘ Sum.inl,y ∘ f ∘ Sum.inr,?_⟩
    rw [show Sum.elim (y ∘ f ∘ Sum.inl) (y ∘ f ∘ Sum.inr) = y ∘ f from by
      funext i; cases i <;> rfl]
    exact hy
  rintro ⟨x,y,hxy⟩
  refine ⟨Sum.elim (Sum.elim x y) (fun b => if b then m else 0),hxy,?_⟩
  simp [d,Valid,Clause.run]

end
end FullCuts
