import Mathlib

/-!
# A322286: earliest sequence without 4 terms in a weakly increasing arithmetic progression

Source: https://oeis.org/A322286

Name (from the entry): Lexicographically earliest sequence of positive integers without 4 terms
in a weakly increasing arithmetic progression.

Conjecture (comment of the entry): Assuming Erdős's conjecture on arithmetic progressions, for
a fixed positive integer r, the sum of the reciprocals of the numbers n for which the n-th term
is r converges.

Formalization notes.
* Offset 1. Four terms in arithmetic progression means a(i), a(i+s), a(i+2s), a(i+3s) with
  i >= 1, s >= 1 (equally spaced positions, as in the SageMath program of the entry) whose
  values are x, x+d, x+2d, x+3d with d >= 0 (weakly increasing; d = 0, four equal values, is
  allowed). The lexicographically earliest such sequence is the greedy one: a(k) is the least
  positive integer v such that no s >= 1 with 3s < k has a(k-3s), a(k-2s), a(k-s), v in a
  weakly increasing arithmetic progression. (Some v always works, since only finitely many
  values are excluded, so greedy choices never have to be revised.) This reproduces the data
  1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 2, 2, 2, 3, ... The value `a 0` is an unused placeholder
  (it is 1) and never enters the statement, because the term n = 0 of every sum is 1/0 = 0.
* Erdős's conjecture on arithmetic progressions: if A is a set of natural numbers whose sum
  of reciprocals diverges, then A contains arithmetic progressions of every finite length
  (m, m+d, ..., m+(k-1)d with d >= 1). Divergence is stated as non-summability of
  n |-> 1/n on A (as real numbers; 1/0 = 0 in Lean, so whether 0 is in A is irrelevant, and the
  hypothesis is equivalent to the usual version for sets of positive integers).
* The conclusion is, for every r >= 1, summability of n |-> 1/n over {n : a(n) = r}; for
  nonnegative terms this is convergence of the sum of reciprocals.
-/

namespace OMA.S_oeis_a322286

/-- The greedy (lexicographically earliest) sequence: a(k) is the least v >= 1 such that for no
s >= 1 with 3s < k the values a(k-3s), a(k-2s), a(k-s), v are x, x+d, x+2d, x+3d with d >= 0. -/
noncomputable def a : ℕ → ℕ
  | k => sInf {v : ℕ | 1 ≤ v ∧ ∀ s : ℕ, ∀ _h : 1 ≤ s ∧ 3 * s < k, ¬ ∃ d : ℕ,
      a (k - 2 * s) = a (k - 3 * s) + d ∧ a (k - s) = a (k - 3 * s) + 2 * d ∧
      v = a (k - 3 * s) + 3 * d}
termination_by k => k
decreasing_by all_goals omega

/-- Erdős's conjecture on arithmetic progressions: a set of natural numbers with divergent sum
of reciprocals contains arithmetic progressions of every length. -/
def ErdosAPConjecture : Prop :=
  ∀ A : Set ℕ, ¬ Summable (A.indicator (fun n : ℕ => (1 : ℝ) / n)) →
    ∀ k : ℕ, ∃ m d : ℕ, 0 < d ∧ ∀ i < k, m + i * d ∈ A

theorem main : ErdosAPConjecture →
    ∀ r : ℕ, 1 ≤ r → Summable (fun n : ℕ => if a n = r then (1 : ℝ) / n else 0) := by
  sorry

end OMA.S_oeis_a322286
