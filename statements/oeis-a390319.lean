import Mathlib

/-!
# OEIS A390319: Numbers k with exactly five coincident values among the fractions (2k mod m)/m

Source: https://oeis.org/A390319
Credit: Sudharsan Rajendiran

A390319 lists the numbers `k` with exactly five coincident values among the fractions
`(2k mod m)/m` for `1 ≤ m ≤ k`, i.e. exactly five distinct rational values occur for at least
two different `m` (example: for `k = 42` the repeated values are `0, 1/2, 4/5, 2/5, 1/3`). The
sequence was conjectured to be finite and to consist exactly of the 11 listed terms
`42, 49, 55, 60, 63, 65, 66, 75, 81, 85, 102`, based on a search through `10^5`; the entry
(Oct 2026) records that this has since been shown.

Conventions: the fractions are taken in `ℚ`, so equal values are compared after reduction, as in
the Mathematica program of the entry (`Counts[Mod[2k, m]/m]`). `coincident k` is the number of
distinct values attained by at least two `m ∈ [1, k]`. The claim is stated for all `k : ℕ`.
-/

namespace OMA.S_oeis_a390319

/-- The fraction `(2k mod m)/m` in `ℚ`. -/
def fr (k m : ℕ) : ℚ := ((2 * k % m : ℕ) : ℚ) / m

/-- The number of distinct values of `(2k mod m)/m`, `1 ≤ m ≤ k`, attained for at least two `m`. -/
def coincident (k : ℕ) : ℕ :=
  (((Finset.Icc 1 k).image (fr k)).filter
    (fun v => 1 < ((Finset.Icc 1 k).filter (fun m => fr k m = v)).card)).card

/-- The 11 conjectured terms. -/
def known : Finset ℕ := {42, 49, 55, 60, 63, 65, 66, 75, 81, 85, 102}

theorem main : ∀ k : ℕ, coincident k = 5 ↔ k ∈ known := by
  sorry

end OMA.S_oeis_a390319
