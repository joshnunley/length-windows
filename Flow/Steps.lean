import Flow.Realized
import Flow.Arithmetic

/-! Ordered systems with an input and an output state. Composition keeps the number of
names that cross a boundary at the maximum of the two parts. -/

namespace FullCuts
open Finset Function
noncomputable section
open scoped Classical

variable {X Y A B C T : Type}

theorem occurs_append {s t : System X} {x : X} :
    Occurs (s ++ t) x ↔ Occurs s x ∨ Occurs t x := by
  simp only [Occurs,List.mem_append,or_and_right,exists_or]

theorem occurs_map {s : System X} {f : X → Y} {y : Y} :
    Occurs (s.map (Clause.map f)) y ↔ ∃ x, Occurs s x ∧ f x = y := by
  simp only [Occurs,List.mem_map]
  constructor
  · rintro ⟨_,⟨c,hc,rfl⟩,i,hi⟩
    cases c <;> exact ⟨_,⟨_,hc,i,rfl⟩,by rw [← hi]; fin_cases i <;> rfl⟩
  rintro ⟨x,⟨c,hc,i,rfl⟩,rfl⟩
  refine ⟨_,⟨c,hc,rfl⟩,?_⟩
  cases c
  · exact ⟨i,by fin_cases i <;> rfl⟩
  exact ⟨i,by fin_cases i <;> rfl⟩

/-- At every boundary at most `k` names are both needed later, or in `Q`, and seen
earlier, or in `P`. -/
def Between (P Q : X → Prop) (s : System X) (k : ℕ) : Prop :=
  ∀ a b, s = a ++ b → ∃ Z : Finset X, Z.card ≤ k ∧
    ∀ x, (Occurs a x ∨ P x) → (Occurs b x ∨ Q x) → x ∈ Z

theorem Between.map {P Q : X → Prop} {s : System X} {k : ℕ} (h : Between P Q s k)
    {f : X → Y} (hf : Injective f) :
    Between (fun y => ∃ x, P x ∧ f x = y) (fun y => ∃ x, Q x ∧ f x = y)
      (s.map (Clause.map f)) k := by
  intro a b hab
  obtain ⟨a,b,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp hab
  obtain ⟨Z,hZ,h⟩ := h a b rfl
  refine ⟨Z.image f,card_image_le.trans hZ,?_⟩
  simp only [occurs_map,← exists_or,← or_and_right]
  rintro y ⟨x,hx,rfl⟩ ⟨x',hx',e⟩
  obtain rfl := hf e
  exact mem_image_of_mem f (h _ hx hx')

theorem Between.append {P Q M : X → Prop} {s t : System X} {k : ℕ}
    (hs : Between P M s k) (ht : Between M Q t k)
    (hst : ∀ x, Occurs s x → Occurs t x → M x) (hP : ∀ x, P x → Occurs t x → M x)
    (hQ : ∀ x, Q x → Occurs s x → M x) (hPQ : ∀ x, P x → Q x → M x) :
    Between P Q (s ++ t) k := by
  intro a b hab
  rcases List.append_eq_append_iff.mp hab with ⟨c,rfl,rfl⟩|⟨c,rfl,rfl⟩
  · obtain ⟨Z,hZ,h⟩ := ht c b rfl
    refine ⟨Z,hZ,fun x hx hy => h x ?_ hy⟩
    rw [occurs_append] at hx
    rcases hx with (hx|hx)|hx
    · right
      exact hy.elim (fun hy => hst x hx (occurs_append.mpr (Or.inr hy))) fun hy => hQ x hy hx
    · exact Or.inl hx
    right
    exact hy.elim (fun hy => hP x hx (occurs_append.mpr (Or.inr hy))) fun hy => hPQ x hx hy
  obtain ⟨Z,hZ,h⟩ := hs a c rfl
  refine ⟨Z,hZ,fun x hx hy => h x hx ?_⟩
  rw [occurs_append] at hy
  rcases hy with (hy|hy)|hy
  · exact Or.inl hy
  · right
    exact hx.elim (fun hx => hst x (occurs_append.mpr (Or.inl hx)) hy) fun hx => hP x hx hy
  right
  exact hx.elim (fun hx => hQ x hy (occurs_append.mpr (Or.inl hx))) fun hx => hPQ x hx hy

/-- A relation between an input state on `A` and an output state on `B` given by at most
`n` ordered equations with at most `k` names across every boundary, where input names
count from the start and output names until the end. -/
def Step (n k : ℕ) (r : ℕ → (A → ℕ) → (B → ℕ) → Prop) : Prop :=
  ∃ (T : Type) (s : System (A ⊕ B ⊕ T)), s.length ≤ n ∧
    Between (fun x => ∃ a, x = .inl a) (fun x => ∃ b, x = .inr (.inl b)) s k ∧
    ∀ m x y, r m x y ↔ ∃ z, Valid s m (Sum.elim x (Sum.elim y z))

theorem Step.congr {n k : ℕ} {r r' : ℕ → (A → ℕ) → (B → ℕ) → Prop} (h : Step n k r)
    (e : ∀ m x y, r m x y ↔ r' m x y) : Step n k r' := by
  have : r = r' := funext fun m => funext fun x => funext fun y => propext (e m x y)
  exact this ▸ h

theorem Step.relax {n k n' k' : ℕ} {r : ℕ → (A → ℕ) → (B → ℕ) → Prop} (h : Step n k r)
    (hn : n ≤ n') (hk : k ≤ k') : Step n' k' r := by
  obtain ⟨T,s,hs,hb,h⟩ := h
  refine ⟨T,s,hs.trans hn,fun a b hab => ?_,h⟩
  obtain ⟨Z,hZ,h'⟩ := hb a b hab
  exact ⟨Z,hZ.trans hk,h'⟩

/-- Doing one step after another, with the middle state hidden. -/
theorem Step.comp {n n' k : ℕ} {r : ℕ → (A → ℕ) → (B → ℕ) → Prop}
    {r' : ℕ → (B → ℕ) → (C → ℕ) → Prop} (h : Step n k r) (h' : Step n' k r') :
    Step (n + n') k (fun m x y => ∃ u, r m x u ∧ r' m u y) := by
  obtain ⟨T,s,hs,hb,h⟩ := h
  obtain ⟨T',s',hs',hb',h'⟩ := h'
  let f : A ⊕ B ⊕ T → A ⊕ C ⊕ (B ⊕ T ⊕ T') :=
    Sum.elim .inl (Sum.elim (fun b => .inr (.inr (.inl b))) (fun t => .inr (.inr (.inr (.inl t)))))
  let g : B ⊕ C ⊕ T' → A ⊕ C ⊕ (B ⊕ T ⊕ T') :=
    Sum.elim (fun b => .inr (.inr (.inl b))) (Sum.elim (fun c => .inr (.inl c))
      (fun t => .inr (.inr (.inr (.inr t)))))
  have hf : Injective f := by
    rintro (a|a|a) (b|b|b) h <;> simp [f] at h ⊢ <;> exact h
  have hg : Injective g := by
    rintro (a|a|a) (b|b|b) h <;> simp [g] at h ⊢ <;> exact h
  refine ⟨B ⊕ T ⊕ T',s.map (Clause.map f) ++ s'.map (Clause.map g),
    by simpa using Nat.add_le_add hs hs',?_,fun m x y => ?_⟩
  · have b₁ := hb.map hf
    have b₂ := hb'.map hg
    have e₁ : (fun y => ∃ x, (∃ b, x = Sum.inr (Sum.inl b)) ∧ f x = y) =
        fun y => ∃ b, y = Sum.inr (Sum.inr (Sum.inl b)) := by
      funext y
      apply propext
      constructor
      · rintro ⟨_,⟨b,rfl⟩,rfl⟩; exact ⟨b,rfl⟩
      rintro ⟨b,rfl⟩; exact ⟨_,⟨b,rfl⟩,rfl⟩
    have e₂ : (fun y => ∃ x, (∃ b, x = Sum.inl b) ∧ g x = y) =
        fun y => ∃ b, y = Sum.inr (Sum.inr (Sum.inl b)) := by
      funext y
      apply propext
      constructor
      · rintro ⟨_,⟨b,rfl⟩,rfl⟩; exact ⟨b,rfl⟩
      rintro ⟨b,rfl⟩; exact ⟨_,⟨b,rfl⟩,rfl⟩
    have e₃ : (fun y => ∃ x, (∃ b, x = Sum.inl b) ∧ f x = y) = fun y => ∃ a, y = Sum.inl a := by
      funext y
      apply propext
      constructor
      · rintro ⟨_,⟨b,rfl⟩,rfl⟩; exact ⟨b,rfl⟩
      rintro ⟨b,rfl⟩; exact ⟨_,⟨b,rfl⟩,rfl⟩
    have e₄ : (fun y => ∃ x, (∃ b, x = Sum.inr (Sum.inl b)) ∧ g x = y) =
        fun y => ∃ c, y = Sum.inr (Sum.inl c) := by
      funext y
      apply propext
      constructor
      · rintro ⟨_,⟨b,rfl⟩,rfl⟩; exact ⟨b,rfl⟩
      rintro ⟨b,rfl⟩; exact ⟨_,⟨b,rfl⟩,rfl⟩
    rw [e₁,e₃] at b₁
    rw [e₂,e₄] at b₂
    refine b₁.append b₂ ?_ ?_ ?_ ?_
    · rintro x h₁ h₂
      obtain ⟨u,-,rfl⟩ := occurs_map.mp h₁
      obtain ⟨v,-,hv⟩ := occurs_map.mp h₂
      rcases u with u|u|u <;> rcases v with v|v|v <;> simp [f,g] at hv ⊢
    · rintro _ ⟨a,rfl⟩ h₂
      obtain ⟨v,-,hv⟩ := occurs_map.mp h₂
      rcases v with v|v|v <;> simp [g] at hv
    · rintro _ ⟨a,rfl⟩ h₂
      obtain ⟨v,-,hv⟩ := occurs_map.mp h₂
      rcases v with v|v|v <;> simp [f] at hv
    rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
    simp at hb
  have ef (z : B ⊕ T ⊕ T' → ℕ) : Sum.elim x (Sum.elim y z) ∘ f =
      Sum.elim x (Sum.elim (z ∘ .inl) (z ∘ .inr ∘ .inl)) := by
    ext v; rcases v with v|v|v <;> rfl
  have eg (z : B ⊕ T ⊕ T' → ℕ) : Sum.elim x (Sum.elim y z) ∘ g =
      Sum.elim (z ∘ .inl) (Sum.elim y (z ∘ .inr ∘ .inr)) := by
    ext v; rcases v with v|v|v <;> rfl
  simp only [h,h',valid_append,valid_map,ef,eg]
  constructor
  · rintro ⟨u,⟨z,hz⟩,⟨z',hz'⟩⟩
    exact ⟨Sum.elim u (Sum.elim z z'),hz,hz'⟩
  rintro ⟨z,hz,hz'⟩
  exact ⟨_,⟨_,hz⟩,⟨_,hz'⟩⟩

/-- Any system read as a single step. Its names are counted at every boundary. -/
theorem Built.step [Fintype A] [Fintype B] {n : ℕ} {p : ℕ → (A ⊕ B → ℕ) → Prop} (h : Built n p) :
    Step n (Fintype.card A + Fintype.card B + 3 * n) (fun m x y => p m (Sum.elim x y)) := by
  obtain ⟨T,s,hs,h⟩ := h
  let e := Equiv.sumAssoc A B T
  refine ⟨T,s.map (Clause.map e),by simpa using hs,?_,fun m x y => ?_⟩
  · let names (c : Clause (A ⊕ B ⊕ T)) : Finset (A ⊕ B ⊕ T) := univ.image c.label
    have hn (c) : (names c).card ≤ 3 := by
      refine card_image_le.trans ?_
      rw [card_univ,Fintype.card_fin]
      cases c <;> simp [Clause.arity]
    let l := s.map (Clause.map e)
    have hl : (l.toFinset.biUnion names).card ≤ 3 * n := by
      refine (card_biUnion_le_card_mul _ _ 3 fun c _ => hn c).trans ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_left 3 ((List.toFinset_card_le _).trans (by simpa [l] using hs))
    have hocc (x) (hx : Occurs l x) : x ∈ l.toFinset.biUnion names := by
      obtain ⟨c,hc,i,hi⟩ := hx
      exact mem_biUnion.mpr ⟨c,List.mem_toFinset.mpr hc,mem_image.mpr ⟨i,mem_univ _,hi⟩⟩
    intro a b hab
    refine ⟨univ.image Sum.inl ∪ univ.image (Sum.inr ∘ Sum.inl) ∪ l.toFinset.biUnion names,?_,?_⟩
    · refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
        (Nat.add_le_add ?_ ?_)) hl)
      · exact card_image_le.trans (by rw [card_univ])
      exact card_image_le.trans (by rw [card_univ])
    rintro x (hx|⟨a,rfl⟩) -
    · refine mem_union_right _ (hocc x ?_)
      simp only [l]
      rw [hab,occurs_append]
      exact Or.inl hx
    exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
  have he (z : T → ℕ) : Sum.elim x (Sum.elim y z) ∘ e = Sum.elim (Sum.elim x y) z := by
    ext v; rcases v with (v|v)|v <;> rfl
  simp only [h,valid_map,he]

/-- A step gives a network at the lengths where some input and output states exist. -/
theorem Step.graph {n k : ℕ} {r : ℕ → (A → ℕ) → (B → ℕ) → Prop} (h : Step n k r) :
    Realizes (fun m => ∃ x y, r m x y) (66 * (n + 1) + 6) (71 + 4 * k) := by
  obtain ⟨T,s,hs,hb,h⟩ := h
  let f : (A ⊕ B ⊕ T) → (A ⊕ B ⊕ T) ⊕ Bool := Sum.inl
  let d : Clause ((A ⊕ B ⊕ T) ⊕ Bool) := .two (.inr true) (.inr false)
  let t := s.map (Clause.map f) ++ [d]
  have hlen : t.length = s.length + 1 := by simp [t]
  have hd (x) (hx : Occurs [d] x) : ∃ b, x = Sum.inr b := by
    obtain ⟨c,hc,i,rfl⟩ := hx
    obtain rfl := List.mem_singleton.mp hc
    change Fin 2 at i
    fin_cases i
    · exact ⟨true,rfl⟩
    exact ⟨false,rfl⟩
  have hw : Narrow t k := by
    intro a b hab
    rcases List.append_eq_append_iff.mp hab with ⟨c,rfl,hc⟩|⟨c,hc,rfl⟩
    · refine ⟨∅,by simp,fun x hx hy => ?_⟩
      have h₁ : ∃ u, x = Sum.inr u := hd x (by rw [hc,occurs_append]; exact Or.inr hy)
      obtain ⟨u,rfl⟩ := h₁
      cases c with
      | nil =>
        rw [List.append_nil] at hx
        obtain ⟨v,-,hv⟩ := occurs_map.mp hx
        simp [f] at hv
      | cons c l =>
        rw [List.cons_append,List.cons.injEq] at hc
        obtain ⟨-,hc⟩ := hc
        obtain ⟨-,rfl⟩ := List.append_eq_nil_iff.mp hc.symm
        obtain ⟨_,hc,-⟩ := hy
        simp at hc
    obtain ⟨a,c,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp hc
    obtain ⟨Z,hZ,h⟩ := hb a c rfl
    refine ⟨Z.image f,card_image_le.trans hZ,fun x hx hy => ?_⟩
    obtain ⟨u,hu,rfl⟩ := occurs_map.mp hx
    rcases occurs_append.mp hy with hy|hy
    · obtain ⟨v,hv,e⟩ := occurs_map.mp hy
      obtain rfl := Sum.inl_injective e
      exact mem_image_of_mem _ (h _ (Or.inl hu) (Or.inl hv))
    obtain ⟨b,hb⟩ := hd _ hy
    simp [f] at hb
  refine ((compile_narrow t (by omega) hw).mono (by omega) le_rfl).iff fun m => ?_
  simp only [t,h,valid_append,valid_map]
  constructor
  · rintro ⟨y,hy,_⟩
    refine ⟨y ∘ f ∘ .inl,y ∘ f ∘ .inr ∘ .inl,y ∘ f ∘ .inr ∘ .inr,?_⟩
    rw [show Sum.elim (y ∘ f ∘ .inl)
        (Sum.elim (y ∘ f ∘ .inr ∘ .inl) (y ∘ f ∘ .inr ∘ .inr)) = y ∘ f from by
      ext i; rcases i with i|i|i <;> rfl]
    exact hy
  rintro ⟨x,y,z,h⟩
  refine ⟨Sum.elim (Sum.elim x (Sum.elim y z)) (fun b => if b then m else 0),h,?_⟩
  simp [d,Valid,Clause.run]

end
end FullCuts
