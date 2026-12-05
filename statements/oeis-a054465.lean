import Mathlib

/-!
# A054465: Numbers k such that Sum_{j=1..k} d(j) is an integer where d(j) is the decimal fraction 0.2j (e.g., d(14) = 0.28).

Source: https://oeis.org/A054465
Credit: @jsnider3

Formalizes the conjecture recorded in A054465: the number of k > 0 such that a(k) <= n is
asymptotic to C*log(n), C > 0.

Conventions:
* d(j) is the decimal fraction 0.(2j): the digits of 2j written after the decimal point, i.e.
  2j / 10^L with L the number of decimal digits of 2j (d(14) = 28/100 = 0.28). It is a rational.
* k >= 1 is a term when d(1) + ... + d(k) is an integer (`IsTerm`). This reproduces the listed terms
  4, 20, 349, 474, 3999, 4624, 5000, 35624, 390624, 499999 below 6*10^5.
* The number of k > 0 with a(k) <= n is the number of terms in 1, ..., n (`count n`). Asymptotic to
  C*log(n) means that the ratio tends to 1; `log` is the natural logarithm.
-/

namespace OMA.S_oeis_a054465

/-- The decimal fraction 0.(2j). -/
def d (j : ℕ) : ℚ := (2 * j : ℚ) / 10 ^ (Nat.digits 10 (2 * j)).length

/-- k is a term of A054465. -/
abbrev IsTerm (k : ℕ) : Prop := 0 < k ∧ (∑ j ∈ Finset.Icc 1 k, d j).den = 1

/-- The number of terms that are at most n. -/
def count (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter IsTerm).card

/-- The conjecture recorded in A054465. -/
theorem main : ∃ C : ℝ, 0 < C ∧
    Filter.Tendsto (fun n : ℕ => (count n : ℝ) / (C * Real.log n)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a054465
