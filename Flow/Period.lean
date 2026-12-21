import Flow.AtomBound

/-! An exponential bound for the onset of arithmetic periodicity. -/

namespace FullCuts
open Finset Function
noncomputable section

variable {V W : Type} [Fintype V] [Fintype W] {L : Layers V Hue W} {m : ℕ}

theorem at_zero (hl : Balanced L) : Achieves L 0 :=
  (exact_protocol_iff hl 0).mpr ⟨fun _ _ _ => 0,by simp⟩

theorem take_one (hu : Wiring.Unit L) (hl : Balanced L)
    (hm : Achieves L m) (hp : 0 < m) :
    ∃ b c, m = b+c ∧ 0 < b ∧ b ≤ atomLimit (Fintype.card V) ∧
      Achieves L b ∧ Achieves L c := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m ≤ atomLimit (Fintype.card V)
    · exact ⟨m,0,rfl,hp,h,hm,at_zero hl⟩
    obtain ⟨a,d,rfl,ha,hd,h₁,h₂⟩ := split_length hu hl hm (by omega)
    obtain ⟨b,c,rfl,hb,hle,hu',hv⟩ := ih a (by omega) h₁ ha
    exact ⟨b,c+d,add_assoc _ _ _,hb,hle,hu',add_length hl hv h₂⟩

open scoped Classical
def visited (L : Layers V Hue W) (a m : ℕ) : Finset ℕ :=
  ((range m).filter (Achieves L)).image (· % a)

omit [Fintype V] [Fintype W] in
@[simp] theorem mem_visited {a r} :
    r ∈ visited L a m ↔ ∃ c, (c < m ∧ Achieves L c) ∧ c%a = r := by
  simp [visited]

theorem residue_steps (hu : Wiring.Unit L) (hl : Balanced L) {a}
    (hm : Achieves L m) (hnew : m%a ∉ visited L a m) :
    m ≤ (visited L a m).card * atomLimit (Fintype.card V) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : 0 < m
    · obtain ⟨b,c,rfl,hb,hle,hu',hv⟩ := take_one hu hl hm h
      have hc : c%a ∉ visited L a c := by
        intro h'
        obtain ⟨d,⟨hd,he⟩,heq⟩ := mem_visited.mp h'
        apply hnew
        exact mem_visited.mpr ⟨b+d,⟨by omega,add_length hl hu' he⟩,by
          rw [Nat.add_mod,Nat.add_mod b c,heq]⟩
      have hlt : visited L a c ⊂ visited L a (b+c) := by
        constructor
        · intro r hr
          obtain ⟨d,⟨hd,he⟩,heq⟩ := mem_visited.mp hr
          exact mem_visited.mpr ⟨d,⟨by omega,he⟩,heq⟩
        intro h'
        exact hc (h' (mem_visited.mpr ⟨c,⟨by omega,hv⟩,rfl⟩))
      have ih' := ih c (by omega) hv hc
      have hs := Nat.mul_le_mul_right (atomLimit (Fintype.card V)) (card_lt_card hlt)
      rw [Nat.succ_mul] at hs
      omega
    omega

theorem residue_small (hu : Wiring.Unit L) (hl : Balanced L) {a} (ha : 0 < a)
    (hm : Achieves L m) :
    ∃ r, Achieves L r ∧ r ≤ a * atomLimit (Fintype.card V) ∧ r % a = m % a := by
  classical
  let P (n : ℕ) := Achieves L n ∧ n % a = m % a
  have h : ∃ n, P n := ⟨m,hm,rfl⟩
  let r := Nat.find h
  have h' : P r := Nat.find_spec h
  have hnew : r%a ∉ visited L a r := by
    intro he
    obtain ⟨c,⟨hc,hc'⟩,e⟩ := mem_visited.mp he
    exact Nat.find_min h hc ⟨hc',e.trans h'.2⟩
  have hs : visited L a r ⊆ range a := by
    intro c hc
    obtain ⟨d,_,rfl⟩ := mem_visited.mp hc
    exact mem_range.mpr (Nat.mod_lt _ ha)
  have hb := card_le_card hs
  rw [card_range] at hb
  exact ⟨r,h'.1,(residue_steps hu hl h'.1 hnew).trans (Nat.mul_le_mul_right _ hb),h'.2⟩

theorem fill_residue (hl : Balanced L) {a r} (h : Achieves L a) (hr : Achieves L r)
    (hle : r ≤ m) (he : r%a = m%a) : Achieves L m := by
  have hw : ∀ q : ℕ, Achieves L (r + a*q) := by
    intro q
    induction q with
    | zero => simpa
    | succ q ih =>
      rw [Nat.mul_succ,← add_assoc]
      exact add_length hl ih h
  have hh : r/a ≤ m/a := Nat.div_le_div_right hle
  have he' : m = r + a * (m/a - r/a) := by
    rw [Nat.mul_sub]
    have hm := Nat.mod_add_div m a
    have hr' := Nat.mod_add_div r a
    have hd := Nat.mul_le_mul_left a hh
    omega
  exact he'.symm ▸ hw (m/a - r/a)

theorem periodic (hu : Wiring.Unit L) (hl : Balanced L) {a} (ha : 0 < a)
    (h : Achieves L a) (hm : a * atomLimit (Fintype.card V) ≤ m) :
    Achieves L m ↔ Achieves L (m+a) := by
  refine ⟨fun he => add_length hl he h,fun he => ?_⟩
  obtain ⟨r,hr,hle,e⟩ := residue_small hu hl ha he
  exact fill_residue hl h hr (hle.trans hm) (by simpa using e)

/-- Every nontrivial spectrum has a positive period and a stabilization
time, both singly exponential. -/
theorem regularity (hu : Wiring.Unit L) (hl : Balanced L)
    (he : Achieves L m) (hm : 0 < m) :
    ∃ a, 0 < a ∧ a ≤ height (Fintype.card V) ∧ Achieves L a ∧
      ∀ n ≥ height (Fintype.card V) * atomLimit (Fintype.card V),
        Achieves L n ↔ Achieves L (n+a) := by
  obtain ⟨a,hp,hb,h⟩ := first_bound hu hl he hm
  exact ⟨a,hp,hb,h,fun _ hn => periodic hu hl hp h ((Nat.mul_le_mul_right _ hb).trans hn)⟩

theorem tail_test (hl : Balanced L) {B : ℕ} (hb : 0 < B) :
    (∀ n ≥ B, Achieves L n) ↔ ∀ n ≥ B, n < 2*B → Achieves L n := by
  refine ⟨fun h n hn _ => h n hn,?_⟩
  intro h n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases he : n < 2*B
    · exact h n hn he
    have hh := add_length hl (ih (n-B) (by omega) (by omega))
      (h B le_rfl (by omega))
    rwa [Nat.sub_add_cancel hn] at hh

#print axioms regularity
#print axioms tail_test

end
end FullCuts
