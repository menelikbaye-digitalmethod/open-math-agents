import OMAStatements.S_oeis_a205163

/-! Proof of the formulas of OEIS A205163. A row s is admissible after m values 0..m-1 have been used iff
s 0 ≤ m and (s 1 ≤ m or s 1 = m + 1 = s 0 + 1); the restricted-growth condition of a sequence of rows splits into
this condition for the first row and the same condition for the remaining rows with m replaced by
max(m, s 0 + 1, s 1 + 1) (lemma RGc_cons). So the number N(L, s, m) of admissible row sequences starting with s
satisfies a linear recursion over the states (s, m), m ≤ 4; the states are grouped into 4 classes with the same
number of successors in each class (checked by decide), giving class counts V n c with an explicit linear
recursion. a(n) is a fixed combination U n of them; the recurrence follows by linear algebra (as in the merged
G1-generated proofs, e.g. proofs/oeis-a224141.lean), and the g.f. and the closed form follow from the recurrence and
the initial values. -/

namespace OMAA205163Helpers

open OMA.S_oeis_a205163


open Classical

/-- The rows of the array. -/
abbrev R := Fin 2 → Fin 4

instance (u v : R) : Decidable (BlockOK u v) := by unfold BlockOK; infer_instance

/-- With m values 0..m-1 used before it, the row s introduces new values in order. -/
def rowOK (m : ℕ) (s : R) : Prop := (s 0 : ℕ) ≤ m ∧ ((s 1 : ℕ) ≤ m ∨ ((s 1 : ℕ) = m + 1 ∧ (s 0 : ℕ) = m))

instance (m : ℕ) (s : R) : Decidable (rowOK m s) := by unfold rowOK; infer_instance

/-- The number of values used after the row s. -/
def nm (m : ℕ) (s : R) : ℕ := max m (max ((s 0 : ℕ) + 1) ((s 1 : ℕ) + 1))

/-- Values are introduced in row-major order, the values 0..m-1 being already available. -/
def RGc {L : ℕ} (m : ℕ) (y : Fin L → R) : Prop :=
  ∀ i j, ∀ v : ℕ, v < (y i j : ℕ) →
    v < m ∨ ∃ (i' : Fin L) (j' : Fin 2), ((i' : ℕ) < i ∨ (i' = i ∧ (j' : ℕ) < j)) ∧ (y i' j' : ℕ) = v

/-- Consecutive rows form good blocks. -/
def Blk {L : ℕ} (y : Fin (L + 1) → R) : Prop := ∀ i : Fin L, BlockOK (y i.castSucc) (y i.succ)

lemma RGc_zero_iff {L : ℕ} (x : Fin L → R) : RowMajorNew x ↔ RGc 0 x := by
  unfold RowMajorNew RGc
  constructor
  · intro h i j v hv; exact Or.inr (h i j v hv)
  · intro h i j v hv
    rcases h i j v hv with h1 | h1
    · omega
    · exact h1

lemma lt_nm (m : ℕ) (s : R) (j : Fin 2) : (s j : ℕ) < nm m s := by
  have h0 : (s 0 : ℕ) < nm m s := by
    unfold nm; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have h1 : (s 1 : ℕ) < nm m s := by
    unfold nm; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hj with rfl | rfl
  · exact h0
  · exact h1

lemma RGc_cons {L : ℕ} (m : ℕ) (s : R) (y : Fin L → R) :
    RGc m (Fin.cons s y : Fin (L + 1) → R) ↔ rowOK m s ∧ RGc (nm m s) y := by
  constructor
  · intro h
    have c00 : ∀ v : ℕ, v < (s 0 : ℕ) → v < m := by
      intro v hv
      rcases h 0 0 v (by simpa using hv) with h1 | ⟨i', j', hlt, -⟩
      · exact h1
      · exfalso; simp at hlt
    have c01 : ∀ v : ℕ, v < (s 1 : ℕ) → v < m ∨ v = (s 0 : ℕ) := by
      intro v hv
      rcases h 0 1 v (by simpa using hv) with h1 | ⟨i', j', hlt, hval⟩
      · exact Or.inl h1
      · right
        have hi' : i' = 0 := by
          rcases hlt with h' | ⟨h', -⟩
          · simp at h'
          · exact h'
        have hj' : j' = 0 := by
          rcases hlt with h' | ⟨-, h'⟩
          · simp at h'
          · apply Fin.ext
            simp only [Fin.val_one, Fin.val_zero] at h' ⊢
            omega
        subst hi' hj'
        simpa using hval.symm
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_contra hc
      push_neg at hc
      have := c00 m hc
      omega
    · by_cases h1 : (s 1 : ℕ) ≤ m
      · exact Or.inl h1
      · right
        push_neg at h1
        have h2 := c01 m h1
        have h3 : (s 0 : ℕ) = m := by omega
        refine ⟨?_, h3⟩
        by_contra hne
        have h4 := c01 (m + 1) (by omega)
        omega
    · intro i j v hv
      rcases h i.succ j v (by simpa using hv) with h1 | ⟨i', j', hlt, hval⟩
      · left; unfold nm; exact lt_of_lt_of_le h1 (le_max_left _ _)
      · rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨i'', rfl⟩
        · left
          simp only [Fin.cons_zero] at hval
          rw [← hval]
          exact lt_nm m s j'
        · right
          refine ⟨i'', j', ?_, by simpa using hval⟩
          rcases hlt with h' | ⟨h', h''⟩
          · left; simpa using h'
          · right; exact ⟨Fin.succ_injective _ h', h''⟩
  · rintro ⟨⟨h0, h1⟩, hy⟩ i j v hv
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i'', rfl⟩
    · simp only [Fin.cons_zero] at hv
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases hj with rfl | rfl
      · left; omega
      · rcases h1 with h1 | ⟨h1a, h1b⟩
        · left; omega
        · by_cases hvm : v < m
          · left; exact hvm
          · right
            refine ⟨0, 0, Or.inr ⟨rfl, by simp⟩, ?_⟩
            simp only [Fin.cons_zero]
            omega
    · simp only [Fin.cons_succ] at hv
      rcases hy i'' j v hv with h2 | ⟨i', j', hlt, hval⟩
      · by_cases hvm : v < m
        · left; exact hvm
        · right
          unfold nm at h2
          rw [lt_max_iff, lt_max_iff] at h2
          have key : v = (s 0 : ℕ) ∨ v = (s 1 : ℕ) := by omega
          rcases key with hv0 | hv1
          · exact ⟨0, 0, Or.inl (by simp), by simp [hv0]⟩
          · exact ⟨0, 1, Or.inl (by simp), by simp [hv1]⟩
      · right
        refine ⟨i'.succ, j', ?_, by simpa using hval⟩
        rcases hlt with h' | ⟨rfl, h'⟩
        · left; simpa using h'
        · right; exact ⟨rfl, h'⟩

lemma Blk_cons (L : ℕ) (s : R) (y : Fin (L + 1) → R) :
    Blk (Fin.cons s y : Fin (L + 2) → R) ↔ BlockOK s (y 0) ∧ Blk y := by
  unfold Blk
  rw [Fin.forall_fin_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc]

/-- N L s m: the number of sequences of L + 1 rows starting with s, with good blocks, introducing new values in
order when m values are already used. -/
noncomputable def N (L : ℕ) (s : R) (m : ℕ) : ℕ :=
  ∑ y : Fin (L + 1) → R, if y 0 = s ∧ Blk y ∧ RGc m y then 1 else 0

lemma N_zero (s : R) (m : ℕ) : N 0 s m = if rowOK m s then 1 else 0 := by
  unfold N
  have hR : RGc m (fun _ : Fin (0 + 1) => s) ↔ rowOK m s := by
    have e : (fun _ : Fin (0 + 1) => s) = (Fin.cons s (Fin.elim0 : Fin 0 → R) : Fin 1 → R) := by
      funext i
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
      rw [hi]; rfl
    rw [e, RGc_cons]
    constructor
    · exact fun h => h.1
    · intro h; exact ⟨h, fun i => i.elim0⟩
  have hB : Blk (fun _ : Fin (0 + 1) => s) := fun i => i.elim0
  rw [Finset.sum_eq_single (fun _ => s)]
  · by_cases h : rowOK m s
    · rw [if_pos ⟨rfl, hB, hR.mpr h⟩, if_pos h]
    · rw [if_neg (fun hh => h (hR.mp hh.2.2)), if_neg h]
  · intro y _ hy
    rw [if_neg]
    rintro ⟨h0, -, -⟩
    apply hy
    funext i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    rw [hi, h0]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma N_succ (L : ℕ) (s : R) (m : ℕ) :
    N (L + 1) s m = if rowOK m s then ∑ t : R, (if BlockOK s t then N L t (nm m s) else 0) else 0 := by
  have lhs : N (L + 1) s m = ∑ y : Fin (L + 1) → R,
      if BlockOK s (y 0) ∧ Blk y ∧ rowOK m s ∧ RGc (nm m s) y then 1 else 0 := by
    unfold N
    rw [← (Fin.consEquiv (fun _ : Fin (L + 2) => R)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_eq_single s]
    · show (if (Fin.cons s y : Fin (L + 2) → R) 0 = s ∧ Blk (Fin.cons s y : Fin (L + 2) → R) ∧
          RGc m (Fin.cons s y : Fin (L + 2) → R) then 1 else 0) = _
      rw [Fin.cons_zero, Blk_cons, RGc_cons]
      by_cases h : BlockOK s (y 0) ∧ Blk y ∧ rowOK m s ∧ RGc (nm m s) y
      · rw [if_pos ⟨rfl, ⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩, if_pos h]
      · rw [if_neg (fun hh => h ⟨hh.2.1.1, hh.2.1.2, hh.2.2.1, hh.2.2.2⟩), if_neg h]
    · intro r _ hr
      show (if (Fin.cons r y : Fin (L + 2) → R) 0 = s ∧ Blk (Fin.cons r y : Fin (L + 2) → R) ∧
          RGc m (Fin.cons r y : Fin (L + 2) → R) then 1 else 0) = 0
      rw [Fin.cons_zero, if_neg (fun h => hr h.1)]
    · intro h; exact absurd (Finset.mem_univ s) h
  rw [lhs]
  split_ifs with hrow
  · unfold N
    have e : ∀ t : R, (if BlockOK s t then ∑ y : Fin (L + 1) → R,
        (if y 0 = t ∧ Blk y ∧ RGc (nm m s) y then 1 else 0) else 0) =
        ∑ y : Fin (L + 1) → R, if y 0 = t ∧ BlockOK s t ∧ Blk y ∧ RGc (nm m s) y then 1 else 0 := by
      intro t
      split_ifs with hb
      · apply Finset.sum_congr rfl; intro y _
        by_cases hy : y 0 = t ∧ Blk y ∧ RGc (nm m s) y
        · rw [if_pos hy, if_pos ⟨hy.1, hb, hy.2⟩]
        · rw [if_neg hy, if_neg (fun h => hy ⟨h.1, h.2.2⟩)]
      · symm; apply Finset.sum_eq_zero; intro y _; rw [if_neg (fun h => hb h.2.1)]
    rw [Finset.sum_congr rfl (fun t _ => e t), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_eq_single (y 0)]
    · by_cases h : BlockOK s (y 0) ∧ Blk y ∧ RGc (nm m s) y
      · rw [if_pos ⟨h.1, h.2.1, hrow, h.2.2⟩, if_pos ⟨rfl, h⟩]
      · rw [if_neg (fun hh => h ⟨hh.1, hh.2.1, hh.2.2.2⟩), if_neg (fun hh => h hh.2)]
    · intro t _ ht; rw [if_neg (fun h => ht h.1.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · apply Finset.sum_eq_zero; intro y _; rw [if_neg (fun h => hrow h.2.2.1)]

/-- Index of a row in the class table. -/
def code (r : R) : ℕ := (r 0 : ℕ) + 4 * (r 1 : ℕ)

/-- The class of a state (first row s, m values used): states of one class have the same number of successors
in each class. -/
def cls (s : R) (m : ℕ) : ℕ := ([0, 0, 1, 2, 2, 3, 1, 1, 2, 2, 3, 3, 2, 2, 2, 3, 3, 3, 2, 2, 1, 1, 1, 2, 2, 3, 1, 1, 2, 2, 3, 3, 2, 2, 2, 3, 3, 3, 2, 2, 3, 3, 2, 2, 2, 3, 2, 2, 2, 2, 3, 3, 2, 2, 2, 3, 3, 3, 2, 2, 3, 3, 3, 2, 2, 3, 3, 3, 2, 2, 3, 3, 2, 2, 2, 3, 3, 3, 2, 2] : List ℕ).getD (5 * code s + m) 0

/-- Mt i c: the number of successors in class c of a state of class i. -/
def Mt (i c : ℕ) : ℕ :=
  (([[0, 3, 1, 11],
    [0, 3, 6, 6],
    [0, 0, 15, 0],
    [0, 0, 0, 0]] : List (List ℕ)).getD i []).getD c 0

/-- V n c: the count N n s m of a state (s, m) of class c. -/
def V : ℕ → ℕ → ℕ
  | 0, c => ([1, 1, 1, 0] : List ℕ).getD c 0
  | n + 1, 0 => 3 * V n 1 + V n 2 + 11 * V n 3
  | n + 1, 1 => 3 * V n 1 + 6 * V n 2 + 6 * V n 3
  | n + 1, 2 => 15 * V n 2
  | _ + 1, _ => 0

theorem cls_lt : ∀ s : R, ∀ m < 5, cls s m < 4 := by decide +kernel

theorem nm_lt : ∀ s : R, ∀ m < 5, nm m s < 5 := by decide +kernel

theorem cnt : ∀ s : R, ∀ m < 5, ∀ c < 4,
    (if rowOK m s then ∑ t : R, (if BlockOK s t ∧ cls t (nm m s) = c then 1 else 0) else 0) = Mt (cls s m) c := by
  decide +kernel

theorem cnt0 : ∀ s : R, ∀ m < 5, (if rowOK m s then 1 else 0) = V 0 (cls s m) := by decide +kernel

theorem tcnt : ∀ c < 4, (Finset.univ.filter (fun s : R => cls s 0 = c)).card = ([1, 1, 0, 14] : List ℕ).getD c 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem step (n : ℕ) : ∀ i < 4, (∑ c ∈ Finset.range 4, Mt i c * V n c) = V (n + 1) i := by
  intro i hi
  interval_cases i <;> simp [Finset.sum_range_succ, Mt, V]

theorem regroup (s : R) (m : ℕ) (hm : m < 5) (g : ℕ → ℕ) :
    (if rowOK m s then ∑ t : R, (if BlockOK s t then g (cls t (nm m s)) else 0) else 0) =
      ∑ c ∈ Finset.range 4, (if rowOK m s then ∑ t : R,
        (if BlockOK s t ∧ cls t (nm m s) = c then 1 else 0) else 0) * g c := by
  split_ifs with hrow
  · have h1 : ∀ t : R, (if BlockOK s t then g (cls t (nm m s)) else 0) =
        ∑ c ∈ Finset.range 4, if BlockOK s t ∧ cls t (nm m s) = c then g c else 0 := by
      intro t
      rw [Finset.sum_eq_single (cls t (nm m s))]
      · by_cases hb : BlockOK s t <;> simp [hb]
      · intro c _ hc; rw [if_neg (fun h => hc h.2.symm)]
      · intro h; exact absurd (Finset.mem_range.mpr (cls_lt t (nm m s) (nm_lt s m hm))) h
    rw [Finset.sum_congr rfl (fun t _ => h1 t), Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _
    split_ifs <;> simp
  · simp

theorem N_eq (n : ℕ) : ∀ s : R, ∀ m < 5, N n s m = V n (cls s m) := by
  induction n with
  | zero => intro s m hm; rw [N_zero]; exact cnt0 s m hm
  | succ n ih =>
    intro s m hm
    rw [N_succ n s m]
    have e : ∀ t : R, (if BlockOK s t then N n t (nm m s) else 0) =
        if BlockOK s t then V n (cls t (nm m s)) else 0 := by
      intro t
      rw [ih t (nm m s) (nm_lt s m hm)]
    rw [Finset.sum_congr rfl (fun t _ => e t), regroup s m hm, ← step n (cls s m) (cls_lt s m hm)]
    apply Finset.sum_congr rfl
    intro c hc
    rw [cnt s m hm c (Finset.mem_range.mp hc)]

/-- U n: the number of arrays with n + 1 rows. -/
def U (n : ℕ) : ℕ := V n 0 + V n 1 + 14 * V n 3

theorem a_eq (n : ℕ) : a n = U n := by
  unfold a
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have h1 : (∑ x : Fin (n + 1) → Fin 2 → Fin 4, if Good x then 1 else 0) = ∑ s : R, N n s 0 := by
    unfold N
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_eq_single (y 0)]
    · by_cases hg : Good y
      · rw [if_pos hg, if_pos ⟨rfl, hg.1, (RGc_zero_iff y).mp hg.2⟩]
      · rw [if_neg hg, if_neg (fun h => hg ⟨h.2.1, (RGc_zero_iff y).mpr h.2.2⟩)]
    · intro b _ hb; rw [if_neg (fun h => hb h.1.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  simp only [fun s => N_eq n s 0 (by norm_num)]
  have h2 : (∑ s : R, V n (cls s 0)) =
      ∑ c ∈ Finset.range 4, (Finset.univ.filter (fun s : R => cls s 0 = c)).card * V n c := by
    have h3 : ∀ s : R, V n (cls s 0) = ∑ c ∈ Finset.range 4, if cls s 0 = c then V n c else 0 := by
      intro s
      rw [Finset.sum_eq_single (cls s 0)]
      · simp
      · intro c _ hc; rw [if_neg (fun h => hc h.symm)]
      · intro h; exact absurd (Finset.mem_range.mpr (cls_lt s 0 (by norm_num))) h
    rw [Finset.sum_congr rfl (fun s _ => h3 s), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  rw [h2]
  have h4 : ∀ c ∈ Finset.range 4, (Finset.univ.filter (fun s : R => cls s 0 = c)).card * V n c =
      ([1, 1, 0, 14] : List ℕ).getD c 0 * V n c := by
    intro c hc; rw [tcnt c (Finset.mem_range.mp hc)]
  rw [Finset.sum_congr rfl h4]
  simp [Finset.sum_range_succ, U]

theorem up0 (n : ℕ) : U n = V n 0 + V n 1 + 14 * V n 3 := rfl

theorem up1 (n : ℕ) : U (n + 1) = 6 * V n 1 + 7 * V n 2 + 17 * V n 3 := by
  rw [up0 (n + 1)]
  simp only [V]
  ring

theorem up2 (n : ℕ) : U (n + 2) = 18 * V n 1 + 141 * V n 2 + 36 * V n 3 := by
  rw [show n + 2 = (n + 1) + 1 from rfl, up1 (n + 1)]
  simp only [V]
  ring

theorem up3 (n : ℕ) : U (n + 3) = 54 * V n 1 + 2223 * V n 2 + 108 * V n 3 := by
  rw [show n + 3 = (n + 1) + 2 from rfl, up2 (n + 1)]
  simp only [V]
  ring

theorem kry (n : ℕ) :
    (225 * (V n 3 : ℚ) = 0) := by
  induction n with
  | zero => norm_num [V]
  | succ n ih =>
    have h0 := ih
    simp only [V]; push_cast; linear_combination (0 : ℚ) * h0

theorem a_v1 : a 1 = 13 := by
  rw [show a 1 = U 1 from a_eq _]; decide +kernel

theorem a_v2 : a 2 = 159 := by
  rw [show a 2 = U 2 from a_eq _]; decide +kernel

set_option maxHeartbeats 0 in
theorem a_rec : ∀ m : ℕ, 3 ≤ m → (a m : ℤ) = 18 * (a (m - 1) : ℤ) - 45 * (a (m - 2) : ℤ) := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega]
  rw [show a (k + 3) = U (k + 3) from a_eq _, show a (k + 2) = U (k + 2) from a_eq _, show a (k + 1) = U (k + 1) from a_eq _]
  rw [up3 k, up2 k, up1 k]
  push_cast
  have h := (kry k)
  have hz : 225 * (V k 3 : ℤ) = 0 := by exact_mod_cast h
  linear_combination hz

theorem gf_eq : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  rw [G, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  set F' := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  have e1 : F' * ((1 - 3 * PowerSeries.X) * (1 - 15 * PowerSeries.X)) = F' - PowerSeries.C (18 : ℚ) * (PowerSeries.X ^ 1 * F') + PowerSeries.C (45 : ℚ) * (PowerSeries.X ^ 2 * F') := by
    simp only [map_ofNat, map_one]
    ring
  have e2 : (PowerSeries.X * (13 - 75 * PowerSeries.X) : PowerSeries ℚ) = PowerSeries.C (13 : ℚ) * PowerSeries.X ^ 1 - PowerSeries.C (75 : ℚ) * PowerSeries.X ^ 2 := by
    simp only [map_ofNat, map_one]
    ring
  rw [e1, e2]
  ext n
  simp only [F', map_sub, map_add, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow, PowerSeries.coeff_C]
  by_cases hn : n ≤ 2
  · interval_cases n <;> norm_num [a_v1, a_v2]
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
    have h := a_rec (j + 3) (by omega)
    rw [show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega] at h
    have q : (a (j + 3) : ℚ) = 18 * (a (j + 2) : ℚ) - 45 * (a (j + 1) : ℚ) := by exact_mod_cast h
    simp
    linear_combination q


theorem cl_nat : ∀ m : ℕ, (a (m + 1) : ℚ) = 3 ^ m * (2 * 5 ^ (m + 1) + 3) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl | rfl | hm
    · norm_num [a_v1]
    · norm_num [a_v2]
    · obtain ⟨q, rfl⟩ : ∃ q, m = q + 2 := ⟨m - 2, by omega⟩
      have h1 := ih (q + 1) (by omega)
      have h2 := ih q (by omega)
      have hr := a_rec (q + 2 + 1) (by omega)
      rw [show q + 2 + 1 - 1 = q + 1 + 1 by omega, show q + 2 + 1 - 2 = q + 1 by omega] at hr
      have hq : (a (q + 2 + 1) : ℚ) = 18 * (a (q + 1 + 1) : ℚ) - 45 * (a (q + 1) : ℚ) := by exact_mod_cast hr
      rw [hq, h1, h2]
      ring

theorem closed0 : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = 3 ^ (n - 1) * (2 * 5 ^ n + 3) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [cl_nat m, show m + 1 - 1 = m by omega]

end OMAA205163Helpers

open OMA.S_oeis_a205163 OMAA205163Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a205163.main :=
  ⟨a_rec, gf_eq, closed0⟩
