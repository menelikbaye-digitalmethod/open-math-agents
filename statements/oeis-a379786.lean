import Mathlib

/-!
# A379786: a(n) = A379059(n) - 2*n.

Source: https://oeis.org/A379786
Credit: @stoyanov-x

The sequence A379059 records the index at which the greedy square-difference walk
A377091 first reaches each integer.  Thus A379786(n) is that index minus two
times the value.  The definitions below spell out the walk, including the
positive tie-break used by A377091; `main` states both bounds from A379786.
-/

namespace OMA.S_oeis_a379786

/--
The admissible next values in the greedy walk: the value is unused and its
difference from the current value is a nonzero square.
-/
def StepValid (s : ℕ → ℤ) (n : ℕ) (z : ℤ) : Prop :=
  (∀ i : ℕ, i ≤ n → s i ≠ z) ∧
    ∃ k : ℕ, 0 < k ∧ (k : ℤ) ^ 2 = |s n - z|

/--
The order `0, 1, -1, 2, -2, ...`, used for the positive tie-break in A377091.
-/
def rank (z : ℤ) : ℤ :=
  if 0 < z then 2 * z - 1 else -2 * z

/--
`IsSquareDifferenceWalk s` says that `s` is the lexicographically earliest
sequence defined in A377091: start at zero and repeatedly take the admissible
unused number of least absolute value, preferring the positive number on a tie.
-/
def IsSquareDifferenceWalk (s : ℕ → ℤ) : Prop :=
  s 0 = 0 ∧
    ∀ n : ℕ,
      StepValid s n (s (n + 1)) ∧
        ∀ z : ℤ, StepValid s n z → rank (s (n + 1)) ≤ rank z

/--
OEIS A379786: if the square-difference walk reaches the natural number `n` at
index `k`, then `k - 2*n` satisfies the two conjectured bounds.  Since A379059
is the inverse permutation of A377091, `k - 2*n` is `A379786(n)`.
-/
theorem main :
    ∀ (s : ℕ → ℤ), IsSquareDifferenceWalk s →
      (∀ n k : ℕ, 10 ≤ n → s k = (n : ℤ) →
          |(k : ℤ) - 2 * (n : ℤ)| < 2 * Real.sqrt (n : ℝ)) ∧
        (∀ n k : ℕ, 1000 ≤ n → s k = (n : ℤ) →
          |(k : ℤ) - 2 * (n : ℤ)| < (1.59 : ℝ) * Real.sqrt (n : ℝ)) := by
  sorry

end OMA.S_oeis_a379786

