import Flow.Feed

/-! Causal, possibly interactive nonlinear codes on the layered undirected graph. -/

namespace FullCuts
open Finset Function
noncomputable section

/-- One orientation of one boundary. An alphabet of size one represents silence.
All symbol slots are public, fixed before the message tuple is chosen. -/
structure Tape (Ω A B : Type) (n : ℕ) where
  size : A → B → Fin n → ℕ
  run : Ω → ∀ a b t, Fin (size a b t)

variable {Ω V W I A B : Type} {n : ℕ}

abbrev Tape.Letters (X : Tape Ω A B n) (a b) := ∀ t, Fin (X.size a b t)
def Tape.Before (X : Tape Ω A B n) (p q : Ω) (a : A) (b : B) (t : Fin n) : Prop :=
  ∀ u < t, X.run p a b u = X.run q a b u

def Costs (F R : Tape Ω A B n) (c : A → B → ℕ) (m : ℕ) :=
  ∀ a b, Fintype.card (F.Letters a b) * Fintype.card (R.Letters a b) ≤ 2^(m * c a b)

/-- A fixed finite schedule. Causality is stated directly on the full product
of messages. Identical local histories give identical outgoing symbols. -/
structure Schedule (V W : Type) {I : Type} (P : I → Type) (n : ℕ) where
  x : Tape (∀ i, P i) V I n
  r : Tape (∀ i, P i) V I n
  z : Tape (∀ i, P i) V W n
  s : Tape (∀ i, P i) V W n
  y : Tape (∀ i, P i) W I n
  t : Tape (∀ i, P i) W I n
  source : ∀ p q a i, p i = q i → (∀ v, r.Before p q v i a) →
    ∀ v, x.run p v i a = x.run q v i a
  row : ∀ p q a v, (∀ i, x.Before p q v i a) → (∀ w, s.Before p q v w a) →
    (∀ w, z.run p v w a = z.run q v w a) ∧ (∀ i, r.run p v i a = r.run q v i a)
  col : ∀ p q a w, (∀ v, z.Before p q v w a) → (∀ i, t.Before p q w i a) →
    (∀ i, y.run p w i a = y.run q w i a) ∧ (∀ v, s.run p v w a = s.run q v w a)
  sink : ∀ p q a i, (∀ w, y.Before p q w i a) → ∀ w, t.run p w i a = t.run q w i a
  dec : ∀ p q i, (∀ w, y.run p w i = y.run q w i) → p i = q i

namespace Schedule
variable {P : I → Type} (U : Schedule V W P n)

theorem y_inj : Injective U.y.run := by
  intro p q h
  exact funext fun i => U.dec p q i fun w => by rw [h]

theorem simulate (p q : ∀ i, P i) (h : U.x.run p = U.x.run q ∨ U.z.run p = U.z.run q) :
    U.y.run p = U.y.run q := by
  have he (a : Fin n) :
      (∀ v w, U.z.run p v w a = U.z.run q v w a) ∧
      (∀ v w, U.s.run p v w a = U.s.run q v w a) ∧
      (∀ w i, U.y.run p w i a = U.y.run q w i a) ∧
      (∀ w i, U.t.run p w i a = U.t.run q w i a) := by
    induction a using Fin.strong_induction_on with
    | _ a ih =>
      have hc (w) := U.col p q a w (fun v b hb => (ih b hb).1 v w)
        (fun i b hb => (ih b hb).2.2.2 w i)
      refine ⟨?_,fun v w => (hc w).2 v,fun w => (hc w).1,fun w i =>
        U.sink p q a i (fun r b hb => (ih b hb).2.2.1 r i) w⟩
      rcases h with h|h
      · exact fun v => (U.row p q a v (fun _ _ _ => by rw [h])
          (fun w b hb => (ih b hb).2.1 v w)).1
      intro v w; rw [h]
  exact funext fun w => funext fun i => funext fun a => (he a).2.2.1 w i

theorem x_inj : Injective U.x.run :=
  fun _ _ h => U.y_inj (U.simulate _ _ (Or.inl h))

theorem z_inj : Injective U.z.run :=
  fun _ _ h => U.y_inj (U.simulate _ _ (Or.inr h))

theorem feed_of_silent
    (hr : ∀ v i, Fintype.card (U.r.Letters v i) = 1)
    (hs : ∀ v w, Fintype.card (U.s.Letters v w) = 1)
    (ht : ∀ w i, Fintype.card (U.t.Letters w i) = 1) :
    Feeds P U.x.Letters U.z.Letters U.y.Letters := by
  have hr' p q v i : U.r.run p v i = U.r.run q v i :=
    Fintype.card_le_one_iff.mp (hr _ _).le _ _
  have hs' p q v w : U.s.run p v w = U.s.run q v w :=
    Fintype.card_le_one_iff.mp (hs _ _).le _ _
  have ht' p q w i : U.t.run p w i = U.t.run q w i :=
    Fintype.card_le_one_iff.mp (ht _ _).le _ _
  exact ⟨U.x.run,U.z.run,U.y.run,
    fun p q i h v => funext fun a => U.source p q a i h
      (fun r _ _ => congrFun (hr' p q r i) _) v,
    fun p q v h w => funext fun a => (U.row p q a v (fun i _ _ => congrFun (h i) _)
      (fun r _ _ => congrFun (hs' p q v r) _)).1 w,
    fun p q w h i => funext fun a => (U.col p q a w (fun v _ _ => congrFun (h v) _)
      (fun j _ _ => congrFun (ht' p q w j) _)).1 i,U.dec⟩

end Schedule

end
end FullCuts
