import Flow.Bits

/-! Nondeterministic Boolean circuits and projected three-term formulas have the same size
up to a constant factor. -/

namespace FullCuts
open Finset Function
noncomputable section
open scoped Classical

/-- A gate with two input wires and an arbitrary truth table. -/
structure Gate where
  op : Bool → Bool → Bool
  left : ℕ
  right : ℕ

/-- Wires are numbered in order. Every gate appends one wire to the store. Reading a wire
that does not exist gives false. -/
def run (g : List Gate) (st : List Bool) : List Bool :=
  g.foldl (fun st a => st ++ [a.op (st.getD a.left false) (st.getD a.right false)]) st

/-- A nondeterministic circuit on `r` input bits: the number of guessed bits and the gates.
The last wire is the output. -/
structure Guess where
  bits : ℕ
  gates : List Gate

def Guess.size (c : Guess) : ℕ := c.bits + c.gates.length

/-- Some choice of the guessed bits makes the output true. -/
def Guess.Accepts (c : Guess) {r : ℕ} (x : Fin r → Bool) : Prop :=
  ∃ y : Fin c.bits → Bool, (run c.gates (List.ofFn x ++ List.ofFn y)).getLast? = some true

theorem run_append (g h : List Gate) (st : List Bool) : run (g ++ h) st = run h (run g st) :=
  List.foldl_append

/-! ### From circuits to formulas -/

variable {A : Type}

theorem projects_wire (l : List A) (i : ℕ) :
    ∃ q : Bool ⊕ A, ∀ x : A → Bool, (l.map x).getD i false = Sum.elim id x q := by
  by_cases h : i < l.length
  · exact ⟨.inr l[i],fun x => by simp [List.getD_eq_getElem?_getD,h]⟩
  exact ⟨.inl false,fun x => by
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (not_lt.mp h)]⟩

theorem projects_gate (l : List A) (g : Gate) :
    Projects 8 fun x : A ⊕ Unit → Bool =>
      x (.inr ()) = g.op ((l.map (x ∘ .inl)).getD g.left false)
        ((l.map (x ∘ .inl)).getD g.right false) := by
  obtain ⟨p,hp⟩ := projects_wire l g.left
  obtain ⟨q,hq⟩ := projects_wire l g.right
  simp only [hp,hq]
  rcases p with p | p <;> rcases q with q | q
  · exact Projects.three (fun u _ _ => u = g.op p q) (Sum.inr ()) (Sum.inr ()) (Sum.inr ())
  · exact Projects.three (fun u v _ => u = g.op p v) (Sum.inr ()) (Sum.inl q) (Sum.inr ())
  · exact Projects.three (fun u v _ => u = g.op v q) (Sum.inr ()) (Sum.inl p) (Sum.inr ())
  exact Projects.three (fun u v w => u = g.op v w) (Sum.inr ()) (Sum.inl p) (Sum.inl q)

theorem projects_run (g : List Gate) (l : List A) :
    Projects (8 * g.length + 8) fun x => (run g (l.map x)).getLast? = some true := by
  induction g generalizing A with
  | nil =>
    simp only [run,List.foldl_nil,List.getLast?_map]
    cases h : l.getLast? with
    | none =>
      obtain rfl := List.getLast?_eq_none_iff.mp h
      let e : Formula (A ⊕ Unit) := [fun _ => (.inr (),true),fun _ => (.inr (),false)]
      refine ⟨Unit,e,by simp [e],fun x => ?_⟩
      simp [e,Satisfies]
    | some a =>
      refine (Projects.three (fun u _ _ => u = true) a a a).congr fun x => ?_
      simp
  | cons a g ih =>
    have h := ih (l.map (Sum.inl (β:=Unit)) ++ [Sum.inr ()])
    refine (((projects_gate l a).both h).hide.relax (by simp; omega)).congr fun x => ?_
    have e (y : Unit → Bool) : (l.map (Sum.inl (β:=Unit)) ++ [Sum.inr ()]).map (Sum.elim x y) =
        l.map x ++ [y ()] := by
      simp [comp_def]
    simp only [e,Sum.elim_inr,Sum.elim_comp_inl]
    constructor
    · rintro ⟨y,h₁,h₂⟩
      rw [h₁] at h₂
      exact h₂
    intro h
    exact ⟨fun _ => _,rfl,h⟩

theorem Guess.projects (c : Guess) (r : ℕ) :
    Projects (8 * c.size + 8) fun x : Fin r → Bool => c.Accepts x := by
  have h := projects_run c.gates (List.ofFn (Sum.inl (α:=Fin r) (β:=Fin c.bits)) ++
    List.ofFn Sum.inr)
  refine (h.hide.relax (by unfold Guess.size; omega)).congr fun x => ?_
  simp only [Guess.Accepts,List.map_append,List.map_ofFn,Sum.elim_comp_inl,Sum.elim_comp_inr]

/-! ### From formulas to circuits -/

/-- Three gates check a clause and update the accumulator, the last wire before them. -/
def clauseGates (w : A → ℕ) (c : Disj A) (p : ℕ) : List Gate :=
  [⟨fun u v => (u == (c 0).2) || (v == (c 1).2),w (c 0).1,w (c 1).1⟩,
    ⟨fun u v => u || (v == (c 2).2),p,w (c 2).1⟩,⟨fun u v => u && v,p-1,p+1⟩]

def formulaGates (w : A → ℕ) : Formula A → ℕ → List Gate
  | [], _ => []
  | c :: f, p => clauseGates w c p ++ formulaGates w f (p+3)

theorem length_formulaGates (w : A → ℕ) (f : Formula A) (p : ℕ) :
    (formulaGates w f p).length = 3 * f.length := by
  induction f generalizing p with
  | nil => rfl
  | cons c f ih => simp [formulaGates,clauseGates,ih]; ring

theorem run_clause (w : A → ℕ) (v : A → Bool) (c : Disj A) (st : List Bool) (z : Bool)
    (h : ∀ i, st[w (c i).1]? = some (v (c i).1)) :
    ∃ a b, run (clauseGates w c (st ++ [z]).length) (st ++ [z]) =
      ((st ++ [z]) ++ [a,b]) ++ [z && decide (∃ i, v (c i).1 = (c i).2)] := by
  have h' (i) (l : List Bool) : (st ++ l).getD (w (c i).1) false = v (c i).1 := by
    have hl := (List.getElem?_eq_some_iff.mp (h i)).1
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left hl,h i]
    rfl
  refine ⟨(v (c 0).1 == (c 0).2) || (v (c 1).1 == (c 1).2),
    ((v (c 0).1 == (c 0).2) || (v (c 1).1 == (c 1).2)) || (v (c 2).1 == (c 2).2),?_⟩
  have e : decide (∃ i, v (c i).1 = (c i).2) =
      (((v (c 0).1 == (c 0).2) || (v (c 1).1 == (c 1).2)) || (v (c 2).1 == (c 2).2)) := by
    rw [Bool.eq_iff_iff]
    simp [Fin.exists_fin_succ,or_assoc]
  rw [e]
  simp only [run,clauseGates,List.foldl_cons,List.foldl_nil,List.append_assoc,h']
  simp [List.getD_eq_getElem?_getD]
  have g (a b : Bool) : (st ++ [z,a,b])[st.length+1+1]'(by simp) = b := by
    rw [List.getElem_append_right (by omega)]
    simp only [show st.length + 1 + 1 - st.length = 2 by omega]
    rfl
  exact congrArg (z && ·) (g _ _)

theorem run_formula (w : A → ℕ) (v : A → Bool) (f : Formula A) (st : List Bool) (z : Bool)
    (h : ∀ c ∈ f, ∀ i, st[w (c i).1]? = some (v (c i).1)) :
    (run (formulaGates w f (st ++ [z]).length) (st ++ [z])).getLast? =
      some (z && decide (Satisfies f v)) := by
  induction f generalizing st z with
  | nil => simp [formulaGates,run,Satisfies]
  | cons c f ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨a,b,hr⟩ := run_clause w v c st z h.1
    have hl : (st ++ [z]).length + 3 = (((st ++ [z]) ++ [a,b]) ++
        [z && decide (∃ i, v (c i).1 = (c i).2)]).length := by simp
    rw [formulaGates,run_append,hr,hl,ih]
    · congr 1
      rw [Bool.and_assoc]
      congr 1
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true,decide_eq_true_iff]
      simp only [Satisfies,List.forall_mem_cons]
    intro c hc i
    rw [List.append_assoc,List.getElem?_append_left (List.getElem?_eq_some_iff.mp (h.2 c hc i)).1]
    exact h.2 c hc i

theorem Projects.guess {n r : ℕ} {p : (Fin r → Bool) → Prop} (h : Projects n p) :
    ∃ c : Guess, c.size ≤ 6 * n + 1 ∧ ∀ x, p x ↔ c.Accepts x := by
  obtain ⟨T,f,hf,h⟩ := h
  -- the hidden variables that occur
  let l : List T := (f.flatMap fun c => (List.ofFn fun i => (c i).1).filterMap Sum.getRight?)
  have hl : l.length ≤ 3 * f.length := by
    simp only [l]
    clear h hf
    induction f with
    | nil => simp
    | cons c f ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have := (List.length_filterMap_le Sum.getRight? (List.ofFn fun i => (c i).1))
      rw [List.length_ofFn] at this
      omega
  have mem {c} (hc : c ∈ f) (i : Fin 3) (t : T) (ht : (c i).1 = .inr t) : t ∈ l :=
    List.mem_flatMap.mpr ⟨c,hc,List.mem_filterMap.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,by simp [ht]⟩⟩
  let w : Fin r ⊕ T → ℕ := Sum.elim (fun i => i) fun t => r + l.idxOf t
  let g : List Gate := ⟨fun _ _ => true,0,0⟩ :: formulaGates w f (r + l.length + 1)
  refine ⟨⟨l.length,g⟩,?_,fun x => ?_⟩
  · simp only [Guess.size,g,List.length_cons,length_formulaGates]
    omega
  have key (y : Fin l.length → Bool) (z : T → Bool)
      (hz : ∀ t (ht : t ∈ l), z t = y ⟨l.idxOf t,List.idxOf_lt_length_iff.mpr ht⟩) :
      (run g (List.ofFn x ++ List.ofFn y)).getLast? =
        some (decide (Satisfies f (Sum.elim x z))) := by
    have hlen : r + l.length + 1 = ((List.ofFn x ++ List.ofFn y) ++ [true]).length := by
      simp [add_assoc]
    have := run_formula w (Sum.elim x z) f (List.ofFn x ++ List.ofFn y) true fun c hc i => by
      rcases hci : (c i).1 with j | t
      · simp [w,List.getElem?_append_left]
      have ht := mem hc i t hci
      have hlt := List.idxOf_lt_length_iff.mpr ht
      simp only [w,Sum.elim_inr]
      rw [List.getElem?_append_right (by simp),List.length_ofFn,Nat.add_sub_cancel_left,
        List.getElem?_ofFn]
      simp [hlt,hz t ht]
    rw [← hlen,Bool.true_and] at this
    exact this
  rw [h]
  simp only [Guess.Accepts]
  constructor
  · rintro ⟨z,hs⟩
    refine ⟨fun i => z (l.get i),?_⟩
    rw [key _ z fun t ht => by simp]
    simpa using hs
  rintro ⟨y,hy⟩
  let z : T → Bool := fun t => if h : t ∈ l then y ⟨l.idxOf t,List.idxOf_lt_length_iff.mpr h⟩
    else false
  rw [key y z fun t ht => by simp only [z,ht,dite_true]] at hy
  exact ⟨z,by simpa using hy⟩

end
end FullCuts
