import Flow.Saturation

/-! Exact criterion for a full-rate interactive code on an undirected three-cut network. -/

namespace FullCuts
open Finset Function
noncomputable section

variable {Ω I V W A B : Type} {m : ℕ}

def silent (Ω A B : Type) : Tape Ω A B 3 :=
  ⟨fun _ _ _ => 1, fun _ _ _ _ => 0⟩

def pulse {c : A → B → ℕ} (u : Fin 3)
    (f : Ω → ∀ a b, Fin (2^(m * c a b))) : Tape Ω A B 3 where
  size a b t := if t = u then 2^(m * c a b) else 1
  run p a b t :=
    ⟨if t = u then (f p a b).val else 0,by
      by_cases h : t = u
      · simp [h]
      simp [h]⟩

variable {c : A → B → ℕ} {f : Ω → ∀ a b, Fin (2^(m * c a b))} {u : Fin 3}

theorem pulse_cost (f : Ω → ∀ a b, Fin (2^(m * c a b))) (u) :
    Costs (pulse u f) (silent Ω A B) c m := by
  intro a b
  unfold Tape.Letters
  rw [Fintype.card_pi,Fintype.card_pi]
  simp only [Fintype.card_fin]
  simp [pulse,silent]

theorem pulse_eq {p q : Ω} {a b} (h : (pulse u f).run p a b u = (pulse u f).run q a b u) :
    f p a b = f q a b := by
  apply Fin.ext
  simpa [pulse] using congrArg Fin.val h

theorem pulse_at {p q : Ω} {a b t} (h : t = u → f p a b = f q a b) :
    (pulse u f).run p a b t = (pulse u f).run q a b t := by
  apply Fin.ext
  by_cases ht : t = u
  · simp [pulse,ht,h ht]
  simp [pulse,ht]

theorem silent_eq (p q : Ω) (a : A) (b : B) (t : Fin 3) :
    (silent Ω A B).run p a b t = (silent Ω A B).run q a b t := rfl

variable [Fintype V] [Fintype I] [Fintype W] {L : Layers V I W}

/-- A table can be sent in three synchronous stages using only forward links. -/
theorem Grid.achieves (h : Grid L m) (hl : Balanced L) : Achieves L m := by
  classical
  let Ω := ∀ i, Msg L m i
  let X := fun v i => Fin (2^(m * L.R v i))
  let E := fun v w => Fin (2^(m * L.M v w))
  let D := fun w i => Fin (2^(m * L.C w i))
  have hf : Feeds (Msg L m) X E D := (feeds_iff hl (fun _ => Fintype.card_fin _)
    (fun _ _ => Fintype.card_fin _) (fun _ _ => Fintype.card_fin _)
    (fun _ _ => Fintype.card_fin _)).mpr h
  obtain ⟨x,z,y,hx,hz,hy,hd⟩ := hf
  let U : Schedule V W (Msg L m) 3 :=
    { x := pulse (c:=L.R) (m:=m) 0 x
      z := pulse (c:=L.M) (m:=m) 1 z
      y := pulse (c:=L.C) (m:=m) 2 y
      r := silent Ω V I
      s := silent Ω V W
      t := silent Ω W I
      source := fun p q a i h _ v => pulse_at (fun _ => hx p q i h v)
      row := fun p q a v h _ => ⟨fun w => pulse_at fun e =>
        hz p q v (fun i => pulse_eq (h i 0 (e.symm ▸ (by decide : (0:Fin 3) < 1)))) w,
        fun i => silent_eq p q v i a⟩
      col := fun p q a w h _ => ⟨fun i => pulse_at fun e =>
        hy p q w (fun v => pulse_eq (h v 1 (e.symm ▸ (by decide : (1:Fin 3) < 2)))) i,
        fun v => silent_eq p q v w a⟩
      sink := fun p q a i _ w => silent_eq p q w i a
      dec := fun p q i h => hd p q i fun w => pulse_eq (congrFun (h w) 2) }
  exact ⟨3,U,pulse_cost x 0,pulse_cost z 1,pulse_cost y 2⟩

/-- Arbitrary interaction and nonlinear symbols at exactly saturated demands
are equivalent to integer routing at the same bit length. -/
theorem exact_protocol_iff (hl : Balanced L) (m : ℕ) :
    Achieves L m ↔ Grid L m := ⟨fun h => h.grid hl,fun h => h.achieves hl⟩

#print axioms exact_protocol_iff

end
end FullCuts
