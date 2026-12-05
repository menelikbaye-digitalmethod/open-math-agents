import Mathlib

/-!
# A292828: Decimal expansion of Product_{k>=1} (1 + exp(-Pi*(2*k-1))).

Source: https://oeis.org/A292828
Credit: @xor2k

Simon Plouffe (Sep 09 2025), in the formula section of A292828:
  Conjecture: Equals Sum_{k>=0} A000700(k) / exp(k*Pi).

The subject of `Equals` is the constant of the entry, which the entry defines by its name as the
infinite product Product_{k>=1} (1 + exp(-Pi*(2*k-1))). So the sentence stated is
  Product_{k>=1} (1 + exp(-Pi*(2*k-1))) = Sum_{k>=0} A000700(k) / exp(k*Pi).
The other formulas of the entry (Equals 2^(1/4) * exp(-Pi/24), Equals A292820 / A292821) are
separate sentences without a conjecture mark and are not part of this statement.

Conventions:
* A000700 (offset 0) is defined by its own name: `a n` is the number of partitions of n into
  distinct odd parts. Such a partition is a finite set of odd natural numbers with sum n (the
  parts are distinct, so a set; an odd natural number is positive). Every part is at most n, so
  the sets are the subsets of {0, ..., n} all of whose elements are odd and whose sum is n.
* The product over k >= 1 is written over the natural numbers k >= 0 with k + 1 in place of k,
  as an unconditional infinite product of real numbers (`tprod`); the series is an unconditional
  infinite sum of real numbers (`tsum`) over k >= 0.
* Review flag: `tprod` and `tsum` have default values (1 and 0) for a divergent family. Here
  both families converge absolutely (all terms are positive, and the proof file establishes
  multipliability and summability on the way), so the equation is the equation of the limits.

Numerical check: a Python copy of the definition of `a` (enumeration of subsets) gives
1, 1, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 5, 5, 5 for n = 0..18, and an equivalent
count agrees with the DATA of A000700: identical for the first 70 terms (all terms of the entry).
The product (199 factors) and the series (400 terms) agree to 138 decimal places and their
digits 1, 0, 4, 3, 2, 9, 8, 2, 6, 2, 6, 4, 4, 6, 8, 7, 0, 1, 2, 5, ... were compared with the
DATA of A292828: identical for the first 105 terms (all terms of the entry).
-/

namespace OMA.S_oeis_a292828

/-- A000700 (offset 0): the number of partitions of n into distinct odd parts, that is the number
of finite sets of odd natural numbers with sum n. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).powerset.filter (fun s => (∀ x ∈ s, Odd x) ∧ ∑ x ∈ s, x = n)).card

/-- Plouffe's conjecture: the constant Product_{k>=1} (1 + exp(-Pi*(2*k-1))) equals
Sum_{k>=0} A000700(k) / exp(k*Pi). -/
theorem main : ∏' k : ℕ, (1 + Real.exp (-Real.pi * (2 * ((k : ℝ) + 1) - 1))) =
    ∑' k : ℕ, (a k : ℝ) / Real.exp ((k : ℝ) * Real.pi) := by
  sorry

end OMA.S_oeis_a292828
