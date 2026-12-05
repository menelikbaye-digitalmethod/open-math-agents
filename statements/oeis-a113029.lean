import Mathlib

/-!
# A113029: a(1) = 2, a(2) = 3; for n > 2, a(n) = least prime equal to the sum of two or more previous terms

Source: https://oeis.org/A113029
Author of the entry: Amarnath Murthy, Jan 03 2006.

Conjecture (from the entry): "A heuristic argument suggests that all primes except 11, 13
and 23 are included in this sequence (tested on first million primes). - Ryan Murphy,
Jan 24 2006"

The entry also records a proof sketch: "Ryan Murphy's heuristic is correct: a(n) = prime(n+3)
for n > 6. ... - Charles R Greathouse IV, Aug 22 2011". (The other comment of the entry, by
Robert G. Wilson v, describes how many previous terms the known terms use; it is an
observation about the computed terms, not a precise claim, and is not stated here.)

Formalization notes.
* Offset 1: `a 1 = 2`, `a 2 = 3`, and `a 0 = 0` is a dummy value.
* `first n` is the set of the first `n` terms. The terms are distinct, so "the sum of two or
  more previous terms" is the sum of a subset `t` of `first n` with at least two elements.
* `step s` is the least prime `p` that is not already a term and is such a sum. "Least prime"
  is read as the least prime not already in the sequence (otherwise 5 = 2 + 3 would repeat
  forever); with the data 2, 3, 5, 7, 17, 19, 29, ... both readings agree. Any such sum is at
  most the sum of all of `s`, so searching `p ≤ s.sum id` loses nothing; the default value 0
  (no such prime) never occurs, but the statement does not depend on that.
* The conjecture is stated as: every prime other than 11, 13, 23 equals `a n` for some n ≥ 1.
-/

namespace OMA.S_oeis_a113029

/-- The least prime that is not in `s` and is the sum of at least two distinct elements of `s`
(0 if there is none). -/
def step (s : Finset ℕ) : ℕ :=
  ((List.range (s.sum id + 1)).find? (fun p =>
    decide (p.Prime ∧ p ∉ s ∧ ∃ t ∈ s.powerset, 2 ≤ t.card ∧ t.sum id = p))).getD 0

/-- The set of the first `n` terms of A113029. -/
def first : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => {2}
  | 2 => {2, 3}
  | (n + 3) => insert (step (first (n + 2))) (first (n + 2))

/-- A113029(n) for n ≥ 1. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | (n + 3) => step (first (n + 2))

theorem main : ∀ p : ℕ, p.Prime → p ≠ 11 → p ≠ 13 → p ≠ 23 → ∃ n : ℕ, 1 ≤ n ∧ a n = p := by
  sorry

end OMA.S_oeis_a113029
