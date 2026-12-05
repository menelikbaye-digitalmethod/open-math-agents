import Mathlib

/-!
# A212490: a(n) <= 2^(n-1) * Product_{k=1..n} A000396(k)

Source: https://oeis.org/A212490
Credit: @max-otc

Claim: a(n), the least m > 1 such that sigma(x)*x = m has exactly n solutions x, satisfies a(n) <= 2^(n-1) * (product of the first n perfect numbers).
Conventions: n >= 1 (offset 1). The k-th perfect number is Nat.nth Nat.Perfect (k-1), and the product runs over indices 0..n-1.
Since 'a(n) <= B' for a least element is equivalent to 'some m with 1 < m <= B has exactly n solutions', the statement is phrased that way. This also asserts that a(n) exists.
Not stated here: nothing else.
-/

namespace OMA.S_oeis_a212490

/-- Number of positive integers x with sigma(x) * x = m. -/
def solCount (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter (fun x => ArithmeticFunction.sigma 1 x * x = m)).card

/-- The k-th perfect number (A000396), indexed from 1. -/
noncomputable def perfectNum (k : ℕ) : ℕ := Nat.nth Nat.Perfect (k - 1)

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ m : ℕ, 1 < m ∧ solCount m = n ∧
      m ≤ 2 ^ (n - 1) * ∏ k ∈ Finset.Icc 1 n, perfectNum k := by
  sorry

end OMA.S_oeis_a212490
