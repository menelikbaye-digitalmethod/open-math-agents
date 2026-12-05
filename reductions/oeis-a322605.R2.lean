import OMAStatements.S_oeis_a322605

-- Reduction oeis-a322605.R2 of A322605: Numbers k such that all k - u are Ulam numbers (A002858) where u is an Ulam number in the range k/2 <= u < k.
-- Credit: @pasta-paul
-- Follows the split of perturbedmuffin's reduction oeis-a322605.R1 (open PR #138968):
-- the finite part H1 (which k <= 44 have the property) is proved here by direct computation
-- of the Ulam numbers below 44; the open tail H2 (no k > 44 has it) is stated as a hypothesis.

/-!
# A322605: the finite part

`H1` says: for `k ≤ 44`, `P k` holds exactly for the 18 listed numbers
`2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 19, 24, 29, 34, 39, 44`.

The proof computes the Ulam numbers below 44 (`1, 2, 3, 4, 6, 8, 11, 13, 16, 18, 26, 28, 36, 38`
— the first 14 of A002858). Each `next` value is proved by an explicit witness: the candidate is
in the candidate set and every smaller `p` is not (both `decide` over the bounded range).
Rewriting them in order gives `ulamL k` for `k ≤ 12` as concrete lists. Then every Ulam number
below 44 is one of the 14 (strong induction on the defining index: a new element is `next`,
which is either one of the first 14 or ≥ 44, because no `p < 44` above the head has exactly one
representation), so `H1` reduces to a finite check over those 14, discharged by `decide`.

`H2` (no `k > 44` has the property) is the open tail and is stated as a hypothesis.
-/

namespace OMA.R_oeis_a322605_R2

open OMA.S_oeis_a322605

/-- `next l = c` when `c` is in the candidate set and every `p < c` is not. -/
theorem next_eq (l : List ℕ) (c : ℕ)
    (hc : l.headD 0 < c ∧ reps l c = 1)
    (hlo : ∀ p : ℕ, p < c → ¬ (l.headD 0 < p ∧ reps l p = 1)) :
    next l = c := by
  have hmem : c ∈ {p : ℕ | l.headD 0 < p ∧ reps l p = 1} := hc
  have hle : sInf {p : ℕ | l.headD 0 < p ∧ reps l p = 1} ≤ c := Nat.sInf_le hmem
  have hge : c ≤ sInf {p : ℕ | l.headD 0 < p ∧ reps l p = 1} := by
    refine le_csInf ⟨c, hmem⟩ ?_
    intro y hy
    simp only [Set.mem_setOf_eq] at hy
    by_contra hcon
    exact hlo y (by omega) hy
  exact le_antisymm hle hge

/-- The 12 concrete `next` values, each by explicit witnesses. -/
lemma next_1 : next [2, 1] = 3 := by
  refine next_eq [2, 1] 3 ⟨by norm_num, ?_⟩ ?_
  · unfold reps; decide
  · decide

lemma next_2 : next [3, 2, 1] = 4 := by
  refine next_eq [3, 2, 1] 4 ⟨by norm_num, ?_⟩ ?_
  · unfold reps; decide
  · decide

lemma next_3 : next [4, 3, 2, 1] = 6 := by
  refine next_eq [4, 3, 2, 1] 6 ⟨by norm_num, ?_⟩ ?_
  · unfold reps; decide
  · decide

lemma next_4 : next [6, 4, 3, 2, 1] = 8 := by
  refine next_eq [6, 4, 3, 2, 1] 8 ⟨by norm_num, ?_⟩ ?_
  · unfold reps; decide
  · decide

lemma next_5 : next [8, 6, 4, 3, 2, 1] = 11 := by
  refine next_eq [8, 6, 4, 3, 2, 1] 11 ⟨by norm_num, ?_⟩ ?_
  · unfold reps; decide
  · decide

lemma next_6 : next [11, 8, 6, 4, 3, 2, 1] = 13 := by
  refine next_eq [11, 8, 6, 4, 3, 2, 1] 13 ⟨by norm_num, ?_⟩ ?_
  · unfold reps; decide
  · decide

lemma next_7 : next [13, 11, 8, 6, 4, 3, 2, 1] = 16 := by
  refine next_eq [13, 11, 8, 6, 4, 3, 2, 1] 16 ⟨by norm_num, ?_⟩ ?_
  · unfold reps; decide
  · decide

lemma next_8 : next [16, 13, 11, 8, 6, 4, 3, 2, 1] = 18 := by
  refine next_eq [16, 13, 11, 8, 6, 4, 3, 2, 1] 18 ⟨by norm_num, ?_⟩ ?_
  · unfold reps; decide
  · decide

lemma next_9 : next [18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 26 := by
  refine next_eq [18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 26 ⟨by norm_num, ?_⟩ ?_
  · unfold reps; decide
  · decide

lemma next_10 : next [26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 28 := by
  refine next_eq [26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 28 ⟨by norm_num, ?_⟩ ?_
  · unfold reps; decide
  · decide

lemma next_11 : next [28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 36 := by
  refine next_eq [28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 36 ⟨by norm_num, ?_⟩ ?_
  · unfold reps; decide
  · decide

lemma next_12 : next [36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 38 := by
  refine next_eq [36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 38 ⟨by norm_num, ?_⟩ ?_
  · unfold reps; decide
  · decide

/-- `ulamL k` for `k ≤ 12`, newest first, by rewriting the 12 `next` steps. -/
lemma ulamL_0 : ulamL 0 = [2, 1] := rfl

lemma ulamL_1 : ulamL 1 = [3, 2, 1] := by
  show next (ulamL 0) :: ulamL 0 = [3, 2, 1]
  rw [ulamL_0, next_1]

lemma ulamL_2 : ulamL 2 = [4, 3, 2, 1] := by
  show next (ulamL 1) :: ulamL 1 = [4, 3, 2, 1]
  rw [ulamL_1, next_2]

lemma ulamL_3 : ulamL 3 = [6, 4, 3, 2, 1] := by
  show next (ulamL 2) :: ulamL 2 = [6, 4, 3, 2, 1]
  rw [ulamL_2, next_3]

lemma ulamL_4 : ulamL 4 = [8, 6, 4, 3, 2, 1] := by
  show next (ulamL 3) :: ulamL 3 = [8, 6, 4, 3, 2, 1]
  rw [ulamL_3, next_4]

lemma ulamL_5 : ulamL 5 = [11, 8, 6, 4, 3, 2, 1] := by
  show next (ulamL 4) :: ulamL 4 = [11, 8, 6, 4, 3, 2, 1]
  rw [ulamL_4, next_5]

lemma ulamL_6 : ulamL 6 = [13, 11, 8, 6, 4, 3, 2, 1] := by
  show next (ulamL 5) :: ulamL 5 = [13, 11, 8, 6, 4, 3, 2, 1]
  rw [ulamL_5, next_6]

lemma ulamL_7 : ulamL 7 = [16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  show next (ulamL 6) :: ulamL 6 = [16, 13, 11, 8, 6, 4, 3, 2, 1]
  rw [ulamL_6, next_7]

lemma ulamL_8 : ulamL 8 = [18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  show next (ulamL 7) :: ulamL 7 = [18, 16, 13, 11, 8, 6, 4, 3, 2, 1]
  rw [ulamL_7, next_8]

lemma ulamL_9 : ulamL 9 = [26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  show next (ulamL 8) :: ulamL 8 = [26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1]
  rw [ulamL_8, next_9]

lemma ulamL_10 : ulamL 10 = [28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  show next (ulamL 9) :: ulamL 9 = [28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1]
  rw [ulamL_9, next_10]

lemma ulamL_11 : ulamL 11 = [36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  show next (ulamL 10) :: ulamL 10 = [36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1]
  rw [ulamL_10, next_11]

lemma ulamL_12 : ulamL 12 = [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  show next (ulamL 11) :: ulamL 11 = [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1]
  rw [ulamL_11, next_12]

/-- Every element of `ulamBelow44` is an Ulam number (it is in `ulamL 12`). -/
lemma mem_ulamBelow44_isUlam (x : ℕ) (h : x ∈ ([1, 2, 3, 4, 6, 8, 11, 13, 16, 18, 26, 28, 36, 38] : List ℕ)) : IsUlam x := by
  unfold IsUlam
  refine ⟨12, ?_⟩
  rw [ulamL_12]
  show x ∈ ([1, 2, 3, 4, 6, 8, 11, 13, 16, 18, 26, 28, 36, 38] : List ℕ).reverse
  exact List.mem_reverse.mpr h

/-- `H1`: up to 44, the property holds exactly for the 18 listed numbers. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 44 →
    (P k ↔ k ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 19, 24, 29, 34, 39, 44} : Finset ℕ))

/-- `H2`: no number above 44 has the property (the open tail). -/
def H2 : Prop := ∀ k : ℕ, 44 < k → ¬ P k

/-- Assembly: `H1` and `H2` give the full statement (same assembly as R1). -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a322605.main := by
  intro h1 h2
  ext k
  simp only [Set.mem_setOf_eq]
  by_cases hk : k ≤ 44
  · rw [h1 k hk]
    simp
  · constructor
    · intro hP
      exact absurd hP (h2 k (by omega))
    · intro hS
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS
      omega

end OMA.R_oeis_a322605_R2
