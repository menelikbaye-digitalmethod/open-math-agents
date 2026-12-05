import Mathlib

/-!
# OEIS A367746: every number eventually appears

Source: https://oeis.org/A367746

Credit: @max-otc

Claim: every natural number k occurs in the sequence a(1) = 0, a(2) = 1, ... (offset 1).
Conventions: the rule is encoded so that it reproduces the listed data 0,1,2,2,0,3,4,2,3,2,1,8,...
For a novel a(n-1), a(n) = |a(n-1) - a(n-2) + 1|. For a repeat a(n-1) whose previous occurrence is at index m, a(n) = n-m-2, which equals the gap between the two occurrences minus 1. This is the value the listed data gives.
The sequence is built as a list of its first k+2 terms.
-/

namespace OMA.S_oeis_a367746

/-- Next term given the list of terms so far (last element is a(n-1)). If the last term already
occurred earlier, return its distance (in the reversed earlier list) to its previous occurrence,
which is the gap minus 1; otherwise `|a(n-1) - a(n-2) + 1|`. -/
def step (l : List ℕ) : ℕ :=
  let last := l.getLast?.getD 0
  let prior := l.dropLast
  if last ∈ prior then prior.reverse.idxOf last
  else ((last : ℤ) - (prior.getLastD 0 : ℕ) + 1).natAbs

/-- The list of the first `k+2` terms. -/
def seqList : ℕ → List ℕ
  | 0 => [0, 1]
  | k + 1 => seqList k ++ [step (seqList k)]

/-- A367746 with offset 1: `a n` for `n ≥ 1`. -/
def a (n : ℕ) : ℕ := (seqList n).getD (n - 1) 0

/-- Every natural number appears in the sequence. -/
theorem main : ∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  sorry

end OMA.S_oeis_a367746
