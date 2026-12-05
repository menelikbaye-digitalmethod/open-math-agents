import Mathlib

/-!
# OEIS A292304: a(n) = [x^n] Product_{k>=1} (1 + n^2*x^k)

Source: https://oeis.org/A292304

Credit: @max-otc

Conjecture: a(n) ~ exp(2*sqrt((Pi^2/6 + 2*log(n)^2)*n)) * (Pi^2/6 + 2*log(n)^2)^(1/4) / (2*sqrt(Pi)*n^(7/4)) as n tends to infinity.
Conventions: offset 0. Only factors with k ≤ n affect the coefficient of x^n, so the product is truncated to k in 1..n.
The asymptotic equivalence is stated in ℝ with real powers.
-/

namespace OMA.S_oeis_a292304

open Polynomial

/-- a(n) = coefficient of x^n in the product over k = 1..n of (1 + n^2 x^k), which equals the infinite product's coefficient. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((∏ k ∈ Finset.Icc 1 n, (1 + C (n ^ 2) * X ^ k : ℕ[X])).coeff n)

/-- The conjectured asymptotic main term. -/
noncomputable def f (n : ℕ) : ℝ :=
  Real.exp (2 * Real.sqrt ((Real.pi ^ 2 / 6 + 2 * Real.log n ^ 2) * n)) *
    (Real.pi ^ 2 / 6 + 2 * Real.log n ^ 2) ^ ((1 : ℝ) / 4) /
    (2 * Real.sqrt Real.pi * (n : ℝ) ^ ((7 : ℝ) / 4))

theorem main : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ)) f := by
  sorry

end OMA.S_oeis_a292304
