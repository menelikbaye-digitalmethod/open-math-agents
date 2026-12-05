import Mathlib

/-!
# OEIS A272397: partitions into parts congruent to 1, 3, 6, 8 (mod 9)

Source: https://oeis.org/A272397
Credit: Sudharsan Rajendiran

A272397(n) is the number of partitions of `n` into parts congruent to 1, 3, 6, 8 (mod 9).
The entry (Matthew C. Russell, Apr 2016; a Kanade-Russell sum side) conjectures that this also equals
the number of partitions `pi_1 ≥ pi_2 ≥ ...` of `n` such that `pi_i - pi_(i+2) ≥ 3` and, if
`pi_i - pi_(i+1) ≤ 1`, then `pi_i + pi_(i+1)` is congruent to 0 (mod 3).

Conventions: the product side counts `Nat.Partition n`. On the sum side a partition is a weakly
decreasing list of positive integers with sum `n`; both conditions apply only to indices where the
parts exist (no zero padding), which matches the example `a(10) = 8` listed in the entry
(`10, 9+1, 8+2, 7+3, 7+2+1, 6+4, 6+3+1, 5+4+1`). Natural-number subtraction is safe since the list is
weakly decreasing.
-/

namespace OMA.S_oeis_a272397

/-- A272397(n): partitions of `n` into parts congruent to 1, 3, 6 or 8 modulo 9. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition n =>
    ∀ i ∈ p.parts, i % 9 = 1 ∨ i % 9 = 3 ∨ i % 9 = 6 ∨ i % 9 = 8)).card

/-- The difference conditions of the conjectured sum side, for a weakly decreasing list `l`. -/
def SumCond (l : List ℕ) : Prop :=
  (∀ i, i + 2 < l.length → 3 ≤ l.getD i 0 - l.getD (i + 2) 0) ∧
    (∀ i, i + 1 < l.length → l.getD i 0 - l.getD (i + 1) 0 ≤ 1 →
      3 ∣ l.getD i 0 + l.getD (i + 1) 0)

/-- The number of partitions of `n` (as weakly decreasing lists of positive parts) satisfying
`SumCond`. -/
noncomputable def sumSide (n : ℕ) : ℕ :=
  Set.ncard {l : List ℕ | l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = n ∧ SumCond l}

/-- The conjectured sum side equals the product side for every `n`. -/
theorem main : ∀ n : ℕ, sumSide n = a n := by
  sorry

end OMA.S_oeis_a272397
