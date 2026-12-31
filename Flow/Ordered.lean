import Flow.Shape

/-! Occurrence cycles in the order of the equations, and the path decomposition of the
rotation construction. -/

namespace FullCuts
open Finset Function
noncomputable section
open scoped Classical

/-! ### Cycles that follow a prescribed order -/

theorem rotate_next {n : ℕ} (i j : Fin n) :
    (i < finRotate n i → i < j → finRotate n i ≤ j) ∧
    (finRotate n i ≤ i → finRotate n i ≤ j ∧ j ≤ i) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    by_cases h : i = Fin.last n
    · subst h
      rw [finRotate_last]
      exact ⟨fun _ hj => absurd (Fin.le_last j) (not_le.mpr hj),
        fun _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩
    have he := coe_finRotate_of_ne_last h
    simp only [Fin.lt_def,Fin.le_def,he]
    omega

theorem rotate_const {n : ℕ} {x : Fin n → ℕ} (h : ∀ i, x (finRotate n i) = x i) (i j) :
    x i = x j := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have h₀ : ∀ k (hk : k < n+1), x ⟨k,hk⟩ = x 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        rw [← ih (by omega),← h ⟨k,by omega⟩]
        congr 1
        apply Fin.ext
        rw [coe_finRotate_of_ne_last]
        intro e
        have := congrArg Fin.val e
        simp at this
        omega
    exact (h₀ i i.isLt).trans (h₀ j j.isLt).symm

/-- One cycle for each name. Going around, a cycle visits the occurrences of its name in
increasing order and then returns from the last to the first. -/
theorem ordered_cycles {H X : Type} [Fintype H] (f : H → X) (κ : H → ℕ) (hκ : Injective κ) :
    ∃ σ : Equiv.Perm H,
      (∀ x : H → ℕ, (∀ i, x (σ i) = x i) ↔ ∃ y : X → ℕ, ∀ i, x i = y (f i)) ∧
      (∀ h, f (σ h) = f h) ∧
      ∀ h u, f u = f h → (κ h < κ (σ h) → κ h < κ u → κ (σ h) ≤ κ u) ∧
        (κ (σ h) ≤ κ h → κ (σ h) ≤ κ u) := by
  let _ : LinearOrder H := LinearOrder.lift' κ hκ
  have le_iff (a b : H) : a ≤ b ↔ κ a ≤ κ b := Iff.rfl
  have lt_iff (a b : H) : a < b ↔ κ a < κ b := by
    rw [← not_le,← not_le,le_iff]
  let e (y : X) : Fin (Fintype.card {h // f h = y}) ≃o {h // f h = y} :=
    Fintype.orderIsoFinOfCardEq _ rfl
  let ρ (y : X) : Equiv.Perm {h // f h = y} := (e y).toEquiv.permCongr (finRotate _)
  let σ : Equiv.Perm H := (Equiv.sigmaFiberEquiv f).permCongr (Equiv.sigmaCongrRight ρ)
  have hσ (y : X) (i) : σ (e y i).1 = (e y (finRotate _ i)).1 := by
    obtain ⟨h,rfl⟩ : ∃ h, h = e y i := ⟨_,rfl⟩
    have hi : (e y).symm (e y i) = i := (e y).symm_apply_apply i
    generalize e y i = h at hi ⊢
    obtain ⟨h,rfl⟩ := h
    change (ρ (f h) ⟨h,rfl⟩).1 = _
    change (e (f h) (finRotate _ ((e (f h)).symm ⟨h,rfl⟩))).1 = _
    rw [hi]
  have rep (h : H) : ∃ i, (e (f h) i).1 = h :=
    ⟨(e (f h)).symm ⟨h,rfl⟩,by rw [OrderIso.apply_symm_apply]⟩
  have hf (h : H) : f (σ h) = f h := by
    obtain ⟨i,hi⟩ := rep h
    conv_lhs => rw [← hi,hσ]
    exact (e (f h) _).2
  refine ⟨σ,fun x => ⟨fun hx => ?_,?_⟩,hf,fun h u hu => ?_⟩
  · refine ⟨fun y => if hy : ∃ h, f h = y then x hy.choose else 0,fun i => ?_⟩
    have hy : ∃ h, f h = f i := ⟨i,rfl⟩
    dsimp only
    rw [dite_eq_left hy]
    have hc := hy.choose_spec
    generalize hy.choose = c at hc
    obtain ⟨a,ha⟩ := rep i
    obtain ⟨b,hb⟩ : ∃ b, (e (f i) b).1 = c :=
      ⟨(e (f i)).symm ⟨c,hc⟩,by rw [OrderIso.apply_symm_apply]⟩
    have := rotate_const (x:=fun k => x (e (f i) k).1) (fun k => by
      rw [← hσ,hx]) a b
    simpa only [ha,hb] using this
  · rintro ⟨y,hy⟩ i
    rw [hy,hy,hf]
  obtain ⟨a,ha⟩ := rep h
  obtain ⟨b,hb⟩ : ∃ b, (e (f h) b).1 = u :=
    ⟨(e (f h)).symm ⟨u,hu⟩,by rw [OrderIso.apply_symm_apply]⟩
  have hs : σ h = (e (f h) (finRotate _ a)).1 := by conv_lhs => rw [← ha,hσ]
  have hr := rotate_next a b
  have hlt (i j) : κ (e (f h) i).1 < κ (e (f h) j).1 ↔ i < j := by
    rw [← lt_iff]
    exact (e (f h)).lt_iff_lt
  have hle (i j) : κ (e (f h) i).1 ≤ κ (e (f h) j).1 ↔ i ≤ j := by
    rw [← le_iff]
    exact (e (f h)).le_iff_le
  rw [hs]
  have h₁ : κ h = κ (e (f h) a).1 := congrArg κ ha.symm
  have h₂ : κ u = κ (e (f h) b).1 := congrArg κ hb.symm
  rw [h₂]
  have h₁' (P : ℕ → Prop) : P (κ h) ↔ P (κ (e (f h) a).1) := by rw [← h₁]
  rw [h₁' (fun n => (n < κ (e (f h) (finRotate _ a)).1 → n < κ (e (f h) b).1 →
    κ (e (f h) (finRotate _ a)).1 ≤ κ (e (f h) b).1) ∧
    (κ (e (f h) (finRotate _ a)).1 ≤ n → κ (e (f h) (finRotate _ a)).1 ≤ κ (e (f h) b).1))]
  simp only [hlt,hle]
  exact ⟨hr.1,fun h => (hr.2 h).1⟩

/-! ### The decomposition -/

namespace Plan
variable {H : Type} [Fintype H] {J : ℕ} (F : Plan H (Fin J))

/-- The equation whose bag contains a private column or an equation column. -/
def home : Col H (Fin J) → Fin J
  | .inl p => F.r p.1
  | .inr (.inl p) => F.r p.1
  | .inr (.inr (.inl p)) => F.r p.1
  | .inr (.inr (.inr (.inl p))) => F.r p.1
  | .inr (.inr (.inr (.inr p))) => p.1

/-- Bags between an occurrence and its predecessor in the cycle. -/
def Spans (j : Fin J) (h : H) : Prop :=
  (F.r h ≤ j ∧ j ≤ F.r (F.σ.symm h)) ∨ (F.r (F.σ.symm h) ≤ j ∧ j ≤ F.r h)

/-- Terminals and everything private to one equation. -/
def Own (j : Fin J) : Site (Row H) Hue (Col H (Fin J)) → Prop
  | .inl _ => True
  | .inr (.inl (.inl p)) => F.r p.1 = j
  | .inr (.inl (.inr (.inl p))) => F.r p.1 = j
  | .inr (.inl (.inr (.inr p))) => F.r p.1 = j
  | .inr (.inr w) => F.home w = j

/-- The rows that carry a cycle across the bag. -/
def Carry (j : Fin J) : Site (Row H) Hue (Col H (Fin J)) → Prop
  | .inr (.inl (.inr (.inl p))) => p.2 = 0 ∧ F.Spans j p.1
  | _ => False

def bag (j : Fin J) : Finset (Site (Row H) Hue (Col H (Fin J))) :=
  univ.filter fun x => F.Own j x ∨ F.Carry j x

theorem own_card (j : Fin J) : (univ.filter (F.Own j)).card ≤ 72 := by
  let w : Site (Row H) Hue (Col H (Fin J)) → ℕ
    | .inl _ => 1
    | .inr (.inl (.inl p)) => if F.r p.1 = j then 1 else 0
    | .inr (.inl (.inr (.inl p))) => if F.r p.1 = j then 1 else 0
    | .inr (.inl (.inr (.inr p))) => if F.r p.1 = j then 1 else 0
    | .inr (.inr (.inl p)) => if F.r p.1 = j then 1 else 0
    | .inr (.inr (.inr (.inl p))) => if F.r p.1 = j then 1 else 0
    | .inr (.inr (.inr (.inr (.inl p)))) => if F.r p.1 = j then 1 else 0
    | .inr (.inr (.inr (.inr (.inr (.inl p))))) => if F.r p.1 = j then 1 else 0
    | .inr (.inr (.inr (.inr (.inr (.inr p))))) => if p.1 = j then 1 else 0
  have h : (univ.filter (F.Own j)).card = 9 + 21 * (fiber F.r j).card := by
    have e : ∑ p : Tag H, (if F.r p.1 = j then 1 else 0) = 3 * (fiber F.r j).card := by
      rw [Fintype.sum_prod_type,fiber,card_filter,mul_sum]
      exact sum_congr rfl fun k _ => by split <;> simp [Hue]
    have e' : ∑ p : Tag (Fin J), (if p.1 = j then 1 else 0) = 3 := by
      rw [Fintype.sum_prod_type,sum_eq_single j]
      · simp [Hue]
      · intro b _ hb; simp [hb]
      simp
    have hw : ∑ x, w x = 9 + 21 * (fiber F.r j).card := by
      simp only [Fintype.sum_sum_type,w,e,e']
      simp [Hue]
      ring
    rw [card_filter,← hw]
    refine sum_congr rfl fun x _ => ?_
    rcases x with x|((p|p|p)|(p|p|p|p|p))
    · exact ite_eq_left trivial
    all_goals exact if_congr Iff.rfl rfl rfl
  rw [h]
  rcases F.size j with h|h <;> omega

theorem mem_bag (j x) : x ∈ F.bag j ↔ F.Own j x ∨ F.Carry j x := by simp [bag]

variable {X : Type} (f : H → X) (κ : H → ℕ)

theorem carry_card (hr : ∀ a b, κ a ≤ κ b → F.r a ≤ F.r b)
    (hκ : Injective κ) (hf : ∀ h, f (F.σ h) = f h)
    (ho : ∀ h u, f u = f h → (κ h < κ (F.σ h) → κ h < κ u → κ (F.σ h) ≤ κ u) ∧
      (κ (F.σ h) ≤ κ h → κ (F.σ h) ≤ κ u)) {k : ℕ}
    (hk : ∀ b : ℕ, ∃ Z : Finset X, Z.card ≤ k ∧
      ∀ a a', f a = f a' → (F.r a : ℕ) < b → b ≤ F.r a' → f a ∈ Z) (j : Fin J) :
    (univ.filter fun h => F.r h ≠ j ∧ F.Spans j h).card ≤ 2 * k := by
  have hs (h) : f (F.σ.symm h) = f h := by
    have := hf (F.σ.symm h)
    rwa [Equiv.apply_symm_apply,eq_comm] at this
  have hlt (a b : H) (h : F.r a < F.r b) : κ a < κ b := by
    by_contra h'
    exact absurd (hr b a (not_lt.mp h')) (not_le.mpr h)
  obtain ⟨Z₁,hZ₁,h₁⟩ := hk (j+1)
  obtain ⟨Z₂,hZ₂,h₂⟩ := hk j
  have e : (univ.filter fun h => F.r h ≠ j ∧ F.Spans j h) ⊆
      (univ.filter fun h => F.r (F.σ.symm h) ≤ j ∧ j < F.r h) ∪
      (univ.filter fun h => F.r h < j ∧ j ≤ F.r (F.σ.symm h)) := by
    intro h hh
    obtain ⟨-,hn,hh⟩ := mem_filter.mp hh
    simp only [mem_filter,mem_univ,true_and,mem_union]
    rcases hh with hh|hh
    · exact Or.inr ⟨lt_of_le_of_ne hh.1 hn,hh.2⟩
    exact Or.inl ⟨hh.1,lt_of_le_of_ne hh.2 (Ne.symm hn)⟩
  refine (card_le_card e).trans ((card_union_le _ _).trans ?_)
  have c₁ : (univ.filter fun h => F.r (F.σ.symm h) ≤ j ∧ j < F.r h).card ≤ Z₁.card := by
    refine card_le_card_of_injOn f (fun h hh => ?_) fun a ha b hb hab => ?_
    · simp only [coe_filter,mem_univ,true_and,Set.mem_ofPred_eq] at hh
      rw [← hs h]
      exact h₁ _ h (hs h) (Nat.lt_succ_of_le hh.1) hh.2
    simp only [coe_filter,mem_univ,true_and,Set.mem_ofPred_eq] at ha hb
    have key (a b : H) (hab : f a = f b) (ha : F.r (F.σ.symm a) ≤ j ∧ j < F.r a)
        (hb : j < F.r b) : κ a ≤ κ b := by
      have := (ho (F.σ.symm a) b ((hab.symm.trans (hs a).symm))).1
      rw [Equiv.apply_symm_apply] at this
      exact this (hlt _ _ (ha.1.trans_lt ha.2)) (hlt _ _ (ha.1.trans_lt hb))
    exact hκ (le_antisymm (key a b hab ha hb.2) (key b a hab.symm hb ha.2))
  have c₂ : (univ.filter fun h => F.r h < j ∧ j ≤ F.r (F.σ.symm h)).card ≤ Z₂.card := by
    refine card_le_card_of_injOn f (fun h hh => ?_) fun a ha b hb hab => ?_
    · simp only [coe_filter,mem_univ,true_and,Set.mem_ofPred_eq] at hh
      exact h₂ h _ (hs h).symm hh.1 hh.2
    simp only [coe_filter,mem_univ,true_and,Set.mem_ofPred_eq] at ha hb
    have key (a b : H) (hab : f a = f b) (ha : F.r a < j ∧ j ≤ F.r (F.σ.symm a)) :
        κ a ≤ κ b := by
      have := (ho (F.σ.symm a) b ((hab.symm.trans (hs a).symm))).2
      rw [Equiv.apply_symm_apply] at this
      exact this (hlt _ _ (ha.1.trans_le ha.2)).le
    exact hκ (le_antisymm (key a b hab ha) (key b a hab.symm hb))
  omega

theorem bag_card {k : ℕ} (j : Fin J)
    (h : (univ.filter fun h => F.r h ≠ j ∧ F.Spans j h).card ≤ 2 * k) :
    (F.bag j).card ≤ 72 + 2 * k := by
  have e : F.bag j ⊆ univ.filter (F.Own j) ∪
      (univ.filter fun h => F.r h ≠ j ∧ F.Spans j h).image
        (fun h => (rowAt Hue _ (N (h,(0:Hue))) : Site (Row H) Hue (Col H (Fin J)))) := by
    intro x hx
    rw [mem_bag] at hx
    simp only [mem_union,mem_filter,mem_univ,true_and,mem_image]
    by_cases ho : F.Own j x
    · exact Or.inl ho
    refine Or.inr ?_
    have hc := hx.resolve_left ho
    rcases x with x|((p|p|p)|x)
    · exact hc.elim
    · exact hc.elim
    · obtain ⟨h,i⟩ := p
      obtain ⟨hi,hs⟩ := hc
      dsimp only at hi hs
      subst hi
      exact ⟨h,⟨ho,hs⟩,rfl⟩
    · exact hc.elim
    exact hc.elim
  exact (card_le_card e).trans ((card_union_le _ _).trans
    (Nat.add_le_add (F.own_card j) (card_image_le.trans h)))

theorem row_home (v : Row H) : ∃ j, F.Own j (rowAt Hue (Col H (Fin J)) v) := by
  rcases v with p|p|p <;> exact ⟨F.r p.1,rfl⟩

theorem port_bag (v : Row H) (i : Hue) :
    ∃ j, rowAt Hue (Col H (Fin J)) v ∈ F.bag j ∧ colAt (Row H) Hue (F.port v i) ∈ F.bag j := by
  have hτ (h) : F.r (F.τ.symm h) = F.r h := by
    have := F.ht (F.τ.symm h)
    rwa [Equiv.apply_symm_apply,eq_comm] at this
  simp only [mem_bag]
  rcases v with p|p|p <;> fin_cases i
  · exact ⟨F.r p.1,Or.inl rfl,Or.inl rfl⟩
  · exact ⟨F.r p.1,Or.inl rfl,Or.inl rfl⟩
  · exact ⟨F.r p.1,Or.inl rfl,Or.inl rfl⟩
  · exact ⟨F.r p.1,Or.inl rfl,Or.inl (hτ p.1)⟩
  · exact ⟨F.r p.1,Or.inl rfl,Or.inl rfl⟩
  · obtain ⟨h,i⟩ := p
    by_cases hi : i = 0
    · subst hi
      refine ⟨F.r (F.σ.symm h),Or.inr ⟨rfl,?_⟩,Or.inl ?_⟩
      · rcases le_total (F.r h) (F.r (F.σ.symm h)) with hh|hh
        · exact Or.inl ⟨hh,le_rfl⟩
        exact Or.inr ⟨le_rfl,hh⟩
      change F.r (F.turn.symm (h,0)).1 = _
      simp [turn]
    refine ⟨F.r h,Or.inl rfl,Or.inl ?_⟩
    change F.r (F.turn.symm (h,i)).1 = _
    simp [turn,hi]
  · exact ⟨F.r p.1,Or.inl rfl,Or.inl rfl⟩
  · exact ⟨F.r p.1,Or.inl rfl,Or.inl rfl⟩
  exact ⟨F.r p.1,Or.inl rfl,Or.inl rfl⟩

theorem spans_mono {i j k : Fin J} {h : H} (hij : i ≤ j) (hjk : j ≤ k)
    (h₁ : F.r h = i ∨ F.Spans i h) (h₂ : F.r h = k ∨ F.Spans k h) :
    F.r h = j ∨ F.Spans j h := by
  unfold Spans at *
  by_cases e : F.r h = j
  · exact Or.inl e
  right
  omega

/-- The path decomposition: one bag for each equation. -/
theorem pathwidth {k : ℕ} (hJ : 0 < J)
    (h : ∀ j, (univ.filter fun h => F.r h ≠ j ∧ F.Spans j h).card ≤ 2 * k) :
    PathwidthLE F.network.graph (71 + 2 * k) := by
  have term (j x) : (Sum.inl x : Site (Row H) Hue (Col H (Fin J))) ∈ F.bag j := by
    rw [mem_bag]; exact Or.inl trivial
  have col (w : Col H (Fin J)) : colAt (Row H) Hue w ∈ F.bag (F.home w) := by
    rw [mem_bag]; exact Or.inl rfl
  have row (v : Row H) : ∃ j, rowAt Hue (Col H (Fin J)) v ∈ F.bag j := by
    obtain ⟨j,hj⟩ := F.row_home v
    exact ⟨j,(F.mem_bag _ _).mpr (Or.inl hj)⟩
  have link (v : Row H) (w : Col H (Fin J)) (h : 0 < F.wiring.hits v w) :
      ∃ j, rowAt Hue (Col H (Fin J)) v ∈ F.bag j ∧ colAt (Row H) Hue w ∈ F.bag j := by
    have hw : w ∈ Set.range (F.wiring.col v) := by
      by_contra h'
      rw [F.wiring.hit_zero v h'] at h
      exact lt_irrefl _ h
    obtain ⟨i,rfl⟩ := hw
    exact F.port_bag v i
  refine ⟨J,F.bag,?_,?_,?_,fun j => ?_⟩
  · rintro (x|(v|w))
    · exact ⟨⟨0,hJ⟩,term _ x⟩
    · exact row v
    exact ⟨_,col w⟩
  · intro u v huv
    rw [Layers.graph_adj] at huv
    rcases u with u|(u|u) <;> rcases v with v|(v|v)
    · exact ⟨⟨0,hJ⟩,term _ u,term _ v⟩
    · obtain ⟨j,hj⟩ := row v
      exact ⟨j,term _ u,hj⟩
    · exact ⟨_,term _ u,col v⟩
    · obtain ⟨j,hj⟩ := row u
      exact ⟨j,hj,term _ v⟩
    · exact absurd huv (lt_irrefl 0)
    · exact link u v huv
    · exact ⟨_,col u,term _ v⟩
    · obtain ⟨j,h₁,h₂⟩ := link v u huv
      exact ⟨j,h₂,h₁⟩
    exact absurd huv (lt_irrefl 0)
  · intro i j l hij hjl x hi hl
    rw [mem_bag] at hi hl ⊢
    rcases x with x|((p|p|p)|x)
    · exact Or.inl trivial
    · have h₁ : F.r p.1 = i := hi.resolve_right id
      have h₂ : F.r p.1 = l := hl.resolve_right id
      exact Or.inl (show F.r p.1 = j by omega)
    · by_cases hp : p.2 = 0
      · have := F.spans_mono (h:=p.1) hij hjl (hi.imp id (·.2)) (hl.imp id (·.2))
        exact this.imp id fun h => ⟨hp,h⟩
      have h₁ : F.r p.1 = i := hi.resolve_right fun h => hp h.1
      have h₂ : F.r p.1 = l := hl.resolve_right fun h => hp h.1
      exact Or.inl (show F.r p.1 = j by omega)
    · have h₁ : F.r p.1 = i := hi.resolve_right id
      have h₂ : F.r p.1 = l := hl.resolve_right id
      exact Or.inl (show F.r p.1 = j by omega)
    have h₁ : F.home x = i := hi.resolve_right id
    have h₂ : F.home x = l := hl.resolve_right id
    exact Or.inl (show F.home x = j by omega)
  have := F.bag_card j (h j)
  omega

end Plan

end
end FullCuts
