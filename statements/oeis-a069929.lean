import Mathlib

/-!
# A069929: Number of k, 1 <= k <= n, such that k^3+1 divides n^3+1.

Source: https://oeis.org/A069929
Credit: @jsnider3

Benoit Cloitre, May 05 2002 (entry attribution and date; the formula is unsigned):
Conjecture: (1/n)*Sum_{k=1..n} a(k) = C*log(log(n)) + o(log(log(n))) with 1 < C < 3/2.

Conventions:
* Both counts start at 1 and include the upper endpoint, as in the offset-1 entry.
* Divisibility is in the naturals. The mean and natural logarithms are real.
* Dividing the mean by log(log(n)) gives the equivalent limit C as n tends to infinity.
-/

namespace OMA.S_oeis_a069929

def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun k => k ^ 3 + 1 ∣ n ^ 3 + 1).card

theorem main : ∃ C : ℝ, 1 < C ∧ C < 3 / 2 ∧
    Filter.Tendsto (fun n : ℕ =>
      ((∑ k ∈ Finset.Icc 1 n, (a k : ℝ)) / n) / Real.log (Real.log n))
      Filter.atTop (nhds C) := by
  sorry

end OMA.S_oeis_a069929
