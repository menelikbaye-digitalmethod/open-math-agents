import Mathlib

/-!
# A067742: middle divisors = odd divisors up to sqrt(2n) minus odd divisors above sqrt(2n)

Source: https://oeis.org/A067742
Credit: @ivillar

Status: known result (N. J. A. Sloane, Jan 03 2021, Theorem 1 (i); conjectured by Omar E. Pol in 2017)

A067742 (offset 1): number of middle divisors of n, i.e., divisors in the half-open interval
[sqrt(n/2), sqrt(n*2)); data 1, 1, 0, 1, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 2, 1, ...

Theorem 1 (i) (N. J. A. Sloane, Jan 03 2021; the results were conjectured by Omar E. Pol in 2017):
a(n) = (number of odd divisors of n <= sqrt(2*n)) - (number of odd divisors of n > sqrt(2*n)).

Formalization: `a n` counts the divisors d of n with sqrt(n/2) ≤ d < sqrt(2n) (real square roots).
`main` is part (i) of Theorem 1 for every n ≥ 1, as an identity of integers.
-/

namespace OMA.S_oeis_a067742

/-- a(n): the number of divisors d of n with sqrt(n/2) ≤ d < sqrt(2n). -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Nat.divisors n).filter
    (fun d : ℕ => Real.sqrt ((n : ℝ) / 2) ≤ (d : ℝ) ∧ (d : ℝ) < Real.sqrt (2 * (n : ℝ)))).card

/-- Theorem 1 (i) of the entry. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (a n : ℤ) =
      (((Nat.divisors n).filter (fun d : ℕ => Odd d ∧ (d : ℝ) ≤ Real.sqrt (2 * (n : ℝ)))).card : ℤ) -
      (((Nat.divisors n).filter (fun d : ℕ => Odd d ∧ Real.sqrt (2 * (n : ℝ)) < (d : ℝ))).card : ℤ) := by
  sorry

end OMA.S_oeis_a067742
