import Mathlib

/-!
# A305444: a(n) = Product_{p is odd and prime and divisor of n} (p - 2).

Source: https://oeis.org/A305444
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a305444

-- definitions the statement needs (no sorry, no axiom)

open Filter
open scoped BigOperators Interval

/-- A305444: the product of `p - 2` over the odd prime divisors of `n`. -/
def oddPrimeFactorProduct (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2), (p - 2)

/-- The twin-prime constant `C₂ = ∏_{p prime, p ≥ 3} (1 - 1/(p - 1)²)`. -/
noncomputable def twinPrimeConstant : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ 3 ≤ p},
    (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2)

/--
The reciprocal of A305444's local factor:
`∏_{p prime, p > 2, p ∣ m} (p - 1)/(p - 2)`.
-/
noncomputable def oddPrimeRatio (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors.filter (fun p => p ≠ 2),
    (((p : ℕ) : ℝ) - 1) / (((p : ℕ) : ℝ) - 2)

/-- The number of prime pairs `(p, p + 2m)` with `p ≤ n`. -/
def primePairCount (m n : ℕ) : ℕ :=
  ((Finset.Icc 2 n).filter
    (fun p => p.Prime ∧ (p + 2 * m).Prime)).card

/-- The logarithmic integral `Li₂(x) = ∫₂ˣ dt/(log t)²`. -/
noncomputable def logarithmicIntegralTwo (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2

/--
Hardy--Littlewood's asymptotic conjecture for prime pairs of fixed difference
`2m`, as stated in the comments of A005597 and cited by A305444.
-/
theorem main :
    ∀ m : ℕ, 1 ≤ m →
      Tendsto
        (fun n : ℕ =>
          (primePairCount m n : ℝ) / logarithmicIntegralTwo (n : ℝ))
        atTop (nhds (2 * twinPrimeConstant * oddPrimeRatio m)) := by
  sorry

end OMA.S_oeis_a305444

