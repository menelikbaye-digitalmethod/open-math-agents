import Mathlib

/-!
# OEIS A292359: E.g.f. Product_{k>=1} (1 - x^k/k)

Source: https://oeis.org/A292359 (OEIS Foundation, CC BY-SA 4.0).

Entry: E.g.f.: Product_{k>=1} (1 - x^k/k) (offset 0; data 1, -1, -1, 1, 2, 26,
-6, 414, ...).

Conjecture (Vaclav Kotesovec, Sep 15 2017): a(n) ~ -(-1)^n * n! / n^2.

Formalization notes:
* a(n) = n! * [x^n] Product_{k>=1} (1 - x^k/k). Factors with k > n do not affect
  the coefficient of x^n, so the product is truncated to k = 1..n and computed
  as a polynomial over ℚ.
* `~` is `Asymptotics.IsEquivalent` as n → ∞.
-/

namespace OMA.S_oeis_a292359

open Polynomial Filter Asymptotics

/-- A292359(n) = n! * [x^n] Product_{k=1..n} (1 - x^k/k). -/
noncomputable def a (n : ℕ) : ℚ :=
  n.factorial * (∏ k ∈ Finset.Icc 1 n, (1 - C (1 / (k : ℚ)) * X ^ k)).coeff n

/-- Kotesovec's conjecture: a(n) ~ -(-1)^n * n! / n^2. -/
theorem main :
    IsEquivalent atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => -(-1) ^ n * (n.factorial : ℝ) / (n : ℝ) ^ 2) := by
  sorry

end OMA.S_oeis_a292359
