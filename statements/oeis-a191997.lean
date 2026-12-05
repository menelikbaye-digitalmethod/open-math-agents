import Mathlib

/-!
# A191997: Denominators of partial products of a Hardy-Littlewood constant.

Source: https://oeis.org/A191997
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a191997

/-- The `j`th prime, with the OEIS indexing `p(1) = 2`. -/
noncomputable def prime (j : ℕ) : ℕ :=
  Nat.nth Nat.Prime (j - 1)

/-- The OEIS partial product
`r(n) = 2 * product_{j=2..n} (1 - 1 / (p(j) - 1)^2)`. -/
noncomputable def partialProduct (n : ℕ) : ℝ :=
  2 * ∏ j ∈ Finset.Icc 2 n, (1 - (1 / ((prime j : ℝ) - 1)) ^ 2)

/-- The limiting Hardy--Littlewood twin-prime constant
`2 * product_{p > 2} (1 - 1 / (p - 1)^2)`. -/
noncomputable def twinPrimeConstant : ℝ :=
  ∏' p : Nat.Primes,
    if (p : ℕ) = 2 then 1
    else 1 - (1 / (((p : ℕ) : ℝ) - 1)) ^ 2

/-- The source's assertion that the partial products converge to the
Hardy--Littlewood constant for the polynomials `x` and `x + 2`. -/
theorem main :
    Filter.Tendsto partialProduct Filter.atTop (nhds twinPrimeConstant) := by
  sorry

end OMA.S_oeis_a191997

