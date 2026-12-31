import Flow.Chunk

/-! The dense construction. Chunks are processed from the last to the first. A register keeps
the number of terms used so far, and adding it once per chunk weights every term by the
number of its chunk. -/

namespace FullCuts
open Finset Function
noncomputable section
open scoped Classical

variable {K b : ℕ}

theorem ChunkSum.zero (w : ℕ) (allow : Fin K → Fin b → Prop) : ChunkSum w allow 0 0 :=
  ⟨0,fun _ _ _ => rfl,by simp,by simp⟩

theorem ChunkSum.add {w : ℕ} {allow : Fin K → Fin b → Prop} {N S N' S' : ℕ}
    (h : ChunkSum w allow N S) (h' : ChunkSum w allow N' S') :
    ChunkSum w allow (N + N') (S + S') := by
  obtain ⟨n,h₁,rfl,rfl⟩ := h
  obtain ⟨n',h₁',rfl,rfl⟩ := h'
  refine ⟨n+n',fun i r h => ?_,?_,?_⟩
  · simp only [Pi.add_apply,h₁ i r h,h₁' i r h]
  · simp only [Pi.add_apply,sum_add_distrib]
  simp only [Pi.add_apply,mul_add,sum_add_distrib]

theorem ChunkSum.single {w : ℕ} {allow : Fin K → Fin b → Prop} {i : Fin K} {r : Fin b}
    (h : allow i r) : ChunkSum w allow 1 (w * i + r) := by
  refine ⟨fun i' r' => if i' = i ∧ r' = r then 1 else 0,fun i' r' h' => ?_,?_,?_⟩
  · refine ite_eq_right ?_
    rintro ⟨rfl,rfl⟩
    exact h' h
  · simp [ite_and]
  simp [ite_and]

theorem ChunkSum.mem {allow : Fin K → Fin b → Prop} {w N S : ℕ} (h : ChunkSum w allow N S)
    (P : AddSubmonoid ℕ) (c : ℕ) (hP : ∀ i r, allow i r → c + (w * i + r) ∈ P) :
    c * N + S ∈ P := by
  obtain ⟨n,h,rfl,rfl⟩ := h
  rw [mul_sum,← sum_add_distrib]
  refine P.sum_mem fun i _ => ?_
  rw [mul_sum,← sum_add_distrib]
  refine P.sum_mem fun r _ => ?_
  rw [← add_mul]
  by_cases hr : allow i r
  · rw [mul_comm,← smul_eq_mul]
    exact P.nsmul_mem (hP i r hr) _
  rw [h i r hr,mul_zero]
  exact P.zero_mem

theorem ChunkSum.le {allow : Fin K → Fin b → Prop} {w N S : ℕ} (h : ChunkSum w allow N S)
    (hp : ∀ i r, allow i r → 0 < w * i + r) : N ≤ S := by
  obtain ⟨n,h,rfl,rfl⟩ := h
  refine sum_le_sum fun i _ => sum_le_sum fun r _ => ?_
  by_cases hr : allow i r
  · exact Nat.le_mul_of_pos_left _ (hp i r hr)
  rw [h i r hr,mul_zero]

/-- The registers after `L` chunks starting with number `t`. -/
def Run (allow : ℕ → Fin K → Fin b → Prop) (t L m : ℕ) (x y : Reg → ℕ) : Prop :=
  ∃ N S : ℕ → ℕ, (∀ s < L, ChunkSum b (allow (t+s)) (N s) (S s)) ∧
    y 0 = x 0 + ∑ s ∈ range L, N s ∧ y 1 = x 1 + L * x 0 + ∑ s ∈ range L, s * N s ∧
    y 2 = x 2 + ∑ s ∈ range L, S s ∧ y 0 ≤ m ∧ y 1 ≤ m ∧ y 2 ≤ m

theorem chunkRows_pos (K b : ℕ) : 14 ≤ chunkRows K b := by unfold chunkRows; omega

theorem run_step (hb : 0 < b) (allow : ℕ → Fin K → Fin b → Prop) (L t : ℕ) :
    Step (L * chunkRows K b + 6) (6 + 3 * chunkRows K b) (Run allow t L) := by
  induction L generalizing t with
  | zero =>
    have h := Built.all (univ : Finset Reg) (fun _ => 2) (p:=fun a m (x : Reg ⊕ Reg → ℕ) =>
      x (.inr a) = x (.inl a) ∧ x (.inr a) ≤ m) fun a _ => build_equal _ _
    refine (h.step.relax (by simp) ?_).congr fun m x y => ?_
    · have := chunkRows_pos K b
      simp only [Fintype.card_fin,sum_const,card_univ,smul_eq_mul]
      omega
    simp only [mem_univ,forall_const,Fin.forall_fin_succ,Sum.elim_inl,Sum.elim_inr,Run,
      Nat.not_lt_zero,IsEmpty.forall_iff,range_zero,sum_empty,add_zero,zero_mul,
      true_and,exists_const]
    simp only [Fin.succ_zero_eq_one,Fin.succ_one_eq_two]
    tauto
  | succ L ih =>
    refine (((ih (t+1)).comp (chunk_step hb (allow t))).relax (by rw [add_mul];omega) le_rfl).congr
      fun m x y => ?_
    constructor
    · rintro ⟨u,⟨N,S,h,h₀,h₁,h₂,-,-,-⟩,N',S',h',h₀',h₁',h₂',h₃⟩
      refine ⟨fun s => s.casesOn N' N,fun s => s.casesOn S' S,fun s hs => ?_,?_,?_,?_,h₃⟩
      · cases s with
        | zero => exact h'
        | succ s =>
          have := h s (by omega)
          rwa [add_right_comm] at this
      · rw [sum_range_succ',h₀',h₀,add_assoc]; rfl
      · rw [sum_range_succ',h₁',h₁,h₀]
        simp only [zero_mul,add_zero,add_mul,one_mul,sum_add_distrib]
        ring
      rw [sum_range_succ',h₂',h₂,add_assoc]; rfl
    rintro ⟨N,S,h,h₀,h₁,h₂,h₃,h₄,h₅⟩
    rw [sum_range_succ'] at h₀ h₁ h₂
    simp only [zero_mul,add_zero,add_mul,one_mul,sum_add_distrib] at h₁
    refine ⟨![x 0 + ∑ s ∈ range L, N (s+1),x 1 + L * x 0 + ∑ s ∈ range L, s * N (s+1),
      x 2 + ∑ s ∈ range L, S (s+1)],⟨fun s => N (s+1),fun s => S (s+1),fun s hs => ?_,
        rfl,rfl,rfl,?_,?_,?_⟩,N 0,S 0,h 0 (by omega),?_,?_,?_,h₃,h₄,h₅⟩
    · have := h (s+1) (by omega)
      rwa [show t + (s+1) = t+1+s by omega] at this
    all_goals simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]; omega

/-- Lengths written with chunk numbers, chunk counts and offsets. -/
def Combo (allow : ℕ → Fin K → Fin b → Prop) (L m : ℕ) : Prop :=
  ∃ N S : ℕ → ℕ, (∀ s < L, ChunkSum b (allow s) (N s) (S s)) ∧
    m = K * b * ∑ s ∈ range L, s * N s + ∑ s ∈ range L, S s

theorem dense_graph (hK : 0 < K) (hb : 0 < b) (allow : ℕ → Fin K → Fin b → Prop) (L : ℕ)
    (hp : ∀ i r, allow 0 i r → 0 < b * i + r) :
    Realizes (Combo allow L) (66 * (L * chunkRows K b + 10 * (K * b).log2 + 24) + 6)
      (71 + 4 * (6 + 3 * chunkRows K b)) := by
  have hc := chunkRows_pos K b
  have h₁ : Step 6 (6 + 3 * chunkRows K b)
      (fun m (x : Empty → ℕ) (y : Reg → ℕ) => ∀ i, y i = 0) := by
    have h := Built.all (univ : Finset Reg) (fun _ => 2) (p:=fun a m (x : Empty ⊕ Reg → ℕ) =>
      x (.inr a) = 0) fun a _ => build_zero _
    refine (h.step.relax (by simp) ?_).congr fun m x y => by simp
    simp only [Fintype.card_fin,Fintype.card_empty,sum_const,card_univ,smul_eq_mul]
    omega
  have h₂ := run_step hb allow L 0
  have h₃ := (mul_step (A:=Reg) (i:=1) (o:=0) (by decide) (K*b)).relax le_rfl
    (show _ ≤ 6 + 3 * chunkRows K b by
      rw [Fintype.card_fin,show bitWidth 3 = 36 from rfl]; omega)
  have h₄ : Step 1 (6 + 3 * chunkRows K b)
      (fun m (x : Reg → ℕ) (y : Empty → ℕ) => x 0 + x 2 = m) := by
    refine ((Built.atom (.two (.inl 0) (.inl 2))).step (A:=Reg) (B:=Empty)).relax le_rfl ?_
    simp only [Fintype.card_fin,Fintype.card_empty]
    omega
  rw [Fintype.card_fin,show bitRows 3 = 10 from rfl] at h₃
  refine ((((h₁.comp h₂).comp h₃).comp h₄).graph.mono (by omega) le_rfl).iff fun m => ?_
  constructor
  · rintro ⟨x,y,v,⟨u,⟨z,hz,N,S,h,h₀,h₁,h₂,-⟩,h₃,h₄,-⟩,h₅⟩
    refine ⟨N,S,fun s hs => by have := h s hs; rwa [zero_add] at this,?_⟩
    rw [hz 0,hz 1,mul_zero,zero_add,zero_add] at h₁
    rw [hz 2,zero_add] at h₂
    rw [← h₅,h₄,(h₃ 2 (by decide)).1,h₁,h₂]
  rintro ⟨N,S,h,hm⟩
  have hD : 0 < K * b := Nat.mul_pos hK hb
  have ha : ∑ s ∈ range L, s * N s ≤ K * b * ∑ s ∈ range L, s * N s :=
    Nat.le_mul_of_pos_left _ hD
  have hn : ∑ s ∈ range L, N s ≤ m := by
    rw [hm]
    refine le_trans ?_ (Nat.add_le_add_right ha _)
    rw [← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    cases s with
    | zero => exact ((h 0 (mem_range.mp hs)).le hp).trans (Nat.le_add_left _ _)
    | succ s => exact (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_add_right _ _)
  refine ⟨fun _ => 0,fun _ => 0,![K * b * ∑ s ∈ range L, s * N s,∑ s ∈ range L, s * N s,
    ∑ s ∈ range L, S s],⟨![∑ s ∈ range L, N s,∑ s ∈ range L, s * N s,∑ s ∈ range L, S s],
      ⟨fun _ => 0,fun _ => rfl,N,S,fun s hs => ?_,?_,?_,?_,hn,?_,?_⟩,?_,rfl,?_⟩,hm.symm⟩
  · rw [zero_add]; exact h s hs
  · simp
  · simp
  · simp
  · simp only [Matrix.cons_val_one,Matrix.cons_val_zero]; omega
  · simp only [Matrix.cons_val]; omega
  · intro a ha
    fin_cases a
    · exact absurd rfl ha
    · simp only [Fin.mk_one,Matrix.cons_val_one,Matrix.cons_val_zero,true_and]; omega
    simp only [Fin.reduceFinMk,Matrix.cons_val,true_and]; omega
  simp only [Matrix.cons_val_zero]; omega

theorem combo_iff (G : Set ℕ) (L m : ℕ) :
    Combo (K:=K) (b:=b) (fun s i r => K * b * s + (b * i + r) ∈ G) L m ↔
      m ∈ AddSubmonoid.closure {g | g ∈ G ∧ g < L * (K * b)} := by
  constructor
  · rintro ⟨N,S,h,rfl⟩
    rw [mul_sum,← sum_add_distrib]
    refine AddSubmonoid.sum_mem _ fun s hs => ?_
    rw [show K * b * (s * N s) = K * b * s * N s from (mul_assoc _ _ _).symm]
    refine (h s (mem_range.mp hs)).mem (AddSubmonoid.closure {g | g ∈ G ∧ g < L * (K * b)})
      (K * b * s) fun i r hg => AddSubmonoid.subset_closure ⟨hg,?_⟩
    have h₁ : b * i + r < K * b := by
      have := i.2
      have := r.2
      calc b * i + r < b * i + b := by omega
        _ = b * (i+1) := by ring
        _ ≤ b * K := Nat.mul_le_mul_left b i.2
        _ = _ := mul_comm _ _
    calc _ < K * b * s + K * b := by omega
      _ = (s+1) * (K * b) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (mem_range.mp hs)
  intro hm
  induction hm using AddSubmonoid.closure_induction with
  | mem g hg =>
    obtain ⟨hg,hl⟩ := hg
    have hD : 0 < K * b := by
      rcases Nat.eq_zero_or_pos (K*b) with h | h
      · rw [h,mul_zero] at hl; omega
      exact h
    have hb : 0 < b := Nat.pos_of_mul_pos_left hD
    let s := g / (K*b)
    let q := g % (K*b)
    have hq : q < K * b := Nat.mod_lt _ hD
    let i : Fin K := ⟨q / b,Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    let r : Fin b := ⟨q % b,Nat.mod_lt _ hb⟩
    have hi : b * i + r = q := Nat.div_add_mod q b
    have hs : K * b * s + (b * i + r) = g := by rw [hi]; exact Nat.div_add_mod g (K*b)
    have hsL : s < L := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    refine ⟨Pi.single s 1,Pi.single s (b * i + r),fun s' _ => ?_,?_⟩
    · by_cases h : s' = s
      · subst h
        rw [Pi.single_eq_same,Pi.single_eq_same]
        refine ChunkSum.single ?_
        change K * b * s + (b * i + r) ∈ G
        rwa [hs]
      rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h]
      exact ChunkSum.zero _ _
    simp only [Pi.single_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_range,hsL,ite_true]
    exact hs.symm
  | zero => exact ⟨0,0,fun _ _ => ChunkSum.zero _ _,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨N,S,h,rfl⟩ := hx
    obtain ⟨N',S',h',rfl⟩ := hy
    refine ⟨N+N',S+S',fun s hs => (h s hs).add (h' s hs),?_⟩
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
    ring

end
end FullCuts
