import Mathlib

/-!
# OEIS A266891: Expansion of Product_{k>=1} (1 + k*x^k)^k

Source: https://oeis.org/A266891

Credit: @max-otc

Claim: log(a(n)) ~ n^(2/3) * (2*log(3*n) - 3) / (4*3^(1/3)) as n tends to infinity.
Conventions: offset 0. a(n) is the coefficient of x^n in the product over k from 1 to n of (1 + k*x^k)^k. Factors with k > n do not affect that coefficient.
The asymptotic claim is stated as Asymptotics.IsEquivalent at atTop, with a(n) cast to ℝ.
-/

namespace OMA.S_oeis_a266891

open Polynomial

/-- a(n) = coefficient of x^n in Product_{k>=1} (1 + k*x^k)^k, computed with the truncated product over k in 1..n. -/
noncomputable def a (n : ℕ) : ℕ :=
  (∏ k ∈ Finset.Icc 1 n, (1 + C k * X ^ k : ℕ[X]) ^ k).coeff n

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => Real.log (a n : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) * (2 * Real.log (3 * (n : ℝ)) - 3)
        / (4 * (3 : ℝ) ^ (1 / 3 : ℝ))) := by
  sorry

end OMA.S_oeis_a266891
