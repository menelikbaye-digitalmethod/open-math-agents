import Mathlib

/-!
# Sequence with upper-bounded distance between same element

Source: https://mathoverflow.net/questions/264961
Credit: @marcusbuffett

Given a set S of positive integers, the asker wants an infinite sequence c such that (1) each
element of S appears in c infinitely many times and (2) between two consecutive occurrences of a
value c_i there are at most c_i elements. The asker states that for S = {2, 4, 5, 6} repeating the
block 2, 6, 4, 2, 5, 4 is feasible, and that for S = {2, 3, 4, 5} it seems no such sequence can be
constructed. This file states both claims. We read the sequence as taking its values in S, as in
the asker's examples; two occurrences i < j of the same value are consecutive when no index
strictly between them carries that value, and then j - i - 1 elements lie between them.
-/

namespace OMA.S_mo_264961

/-- `c` is a sequence for `S` in the sense of the question. -/
def Feasible (S : Set ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ i, c i ∈ S) ∧ (∀ s ∈ S, ∀ N : ℕ, ∃ i, N ≤ i ∧ c i = s) ∧
    ∀ i j, i < j → c i = c j → (∀ k, i < k → k < j → c k ≠ c i) → j - i - 1 ≤ c i

/-- The asker's periodic sequence 2, 6, 4, 2, 5, 4, 2, 6, 4, ... -/
def askerSeq (i : ℕ) : ℕ := [2, 6, 4, 2, 5, 4].getD (i % 6) 0

theorem main : Feasible {2, 4, 5, 6} askerSeq ∧ ¬ ∃ c : ℕ → ℕ, Feasible {2, 3, 4, 5} c := by
  sorry

end OMA.S_mo_264961
