import Mathlib

/-!
# A133205: a fully multiplicative divisor-sum function

Source: https://oeis.org/A133205
Credit: @stoyanov-x

The sequence is fully multiplicative with
`a(p) = p * (p + 1) / 2`. The source conjectures the summatory bound
`sum_{k = 1}^n a(k) = O(n^3 / log n)`.
-/

namespace OMA.S_oeis_a133205

/-- The fully multiplicative function from the OEIS definition. -/
def a (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, (p * (p + 1) / 2) ^ n.factorization p

theorem main :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (a k : ℝ))
      (fun n : ℕ => (n : ℝ) ^ 3 / Real.log (n : ℝ)) := by
  sorry

end OMA.S_oeis_a133205
