import Mathlib

/-!
# A345318: Median absolute deviation of {2*k^2 | k=1..n}.

Source: https://oeis.org/A345318
Credit: @xor2k

Comment section of A345318 (entry by Vladimir Reshetnikov, Jun 13 2021):
  Conjecture: a(n) ~ (sqrt(3)/4) * n^2.
The next comment of the entry says: The conjecture is true. See links. - Sela Fried, Jul 17 2024
(Sela Fried, Proofs of some Conjectures from the OEIS, arXiv:2410.07237, p. 3). No formal proof was
known to us; the asymptotic equivalence is the whole content of the row.

Conventions:
* The median of a finite list of N rational numbers is the mean of the entries at the positions
  (N - 1) / 2 and N / 2 (floor division, counted from 0) of the sorted list: the middle entry for odd
  N and the mean of the two middle entries for even N. This is the convention of the Mathematica
  program of the entry (Median, MedianDeviation) and of the comment on the factor 2 (the factor 2
  makes median and median absolute deviation integers). Sorting is `List.mergeSort` with `≤`; the
  default value 0 of `getD` is never used for N ≥ 1.
* The median absolute deviation of a list is the median of the absolute deviations |x - m| of its
  entries from its median m.
* Offset 1: `a n` is the median absolute deviation of the list 2*1^2, 2*2^2, ..., 2*n^2, as a
  rational number (it happens to be an integer). `a 0 = 0` is a junk value, irrelevant for the claim.
* `~` is `Asymptotics.IsEquivalent` as `n → ∞`, after the cast to ℝ.

Numerical check: a Python copy of the definition (exact fractions) gives 0, 3, 6, 8, 14, 20, 24, 32,
42, 48, 56, 72, 80, 91, 110, 120, 130, 153, 168, 180, ... for n = 1, 2, ...; compared with DATA:
identical for all 56 terms of the entry.
-/

namespace OMA.S_oeis_a345318

open Filter Asymptotics

/-- The median of a list of rationals: the mean of the two middle entries of the sorted list
(which coincide when the length is odd). -/
def median (l : List ℚ) : ℚ :=
  let s := l.mergeSort (fun x y => decide (x ≤ y))
  (s.getD ((l.length - 1) / 2) 0 + s.getD (l.length / 2) 0) / 2

/-- The median absolute deviation: the median of the absolute deviations from the median. -/
def medianAbsDev (l : List ℚ) : ℚ :=
  median (l.map fun x => |x - median l|)

/-- A345318 (offset 1): the median absolute deviation of {2*k^2 | k = 1..n}. -/
def a (n : ℕ) : ℚ :=
  medianAbsDev ((List.range' 1 n).map fun k : ℕ => 2 * (k : ℚ) ^ 2)

/-- The conjecture of the entry: a(n) ~ (sqrt(3)/4) * n^2. -/
theorem main :
    IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n => Real.sqrt 3 / 4 * (n : ℝ) ^ 2) := by
  sorry

end OMA.S_oeis_a345318
