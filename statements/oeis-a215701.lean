import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A215701: The asymptotic count of generalized Fermat primes of exponent 2048

Source: https://oeis.org/A215701 (Henryk Dabrowski)
Exact constant: Dubner and Gallot, https://doi.org/10.1090/S0025-5718-01-01350-3
Credit: @Alienchisel

The OEIS coefficient 0.00352764 approximates the Euler-product constant
C_11 divided by 2048. For an odd prime p, there are 2048 roots of
b^2048 + 1 modulo p if p is 1 modulo 4096, and zero otherwise.
The logarithmic integral is normalized to start at 2.
-/

namespace OMA.S_oeis_a215701

def primeCount (n : ℕ) : ℕ :=
  ((Finset.range (10 ^ n)).filter (fun b => 1 < b ∧ (b ^ 2048 + 1).Prime)).card

noncomputable def localFactor (p : ℕ) : ℝ :=
  let roots : ℝ := if p % 4096 = 1 then 2048 else 0
  (1 - roots / (p : ℝ)) / (1 - 1 / (p : ℝ))

noncomputable def scaledPartialProduct (x : ℕ) : ℝ :=
  Finset.prod ((Finset.range x).filter (fun p => p.Prime ∧ p ≠ 2)) localFactor / 2048

noncomputable def logarithmicIntegral (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹

theorem main :
    ∃ c : ℝ, 0 < c ∧ Filter.Tendsto scaledPartialProduct Filter.atTop (nhds c) ∧
      Filter.Tendsto (fun n : ℕ =>
        (primeCount n : ℝ) / (c * logarithmicIntegral ((10 : ℝ) ^ n)))
        Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a215701
