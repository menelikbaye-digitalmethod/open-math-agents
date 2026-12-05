import Mathlib

/-!
# OEIS A350249: constant term of Product_{k=1..n} (x^(k^2) + 1 + 1/x^(k^2))

Source: https://oeis.org/A350249 (OEIS Foundation, CC BY-SA 4.0).

Entry: a(n) is the constant term in expansion of Product_{k=1..n} (x^(k^2) + 1 + 1/x^(k^2))
(offset 0; data 1, 1, 1, 1, 1, 3, 7, 19, 43, 95, ...).

Conjecture (Vaclav Kotesovec, Feb 04 2022): a(n) ~ sqrt(5) * 3^(n + 1/2) / (2*sqrt(Pi)*n^(5/2)).

Formalization notes:
* The product is taken in the Laurent polynomials `LaurentPolynomial ℤ`, where
  `T m` is x^m for m : ℤ, and a(n) is its coefficient of x^0 (`AddMonoidAlgebra.coeff _ 0`).
* `~` is `Asymptotics.IsEquivalent` as n → ∞.
-/

namespace OMA.S_oeis_a350249

open LaurentPolynomial Filter Asymptotics

/-- The product Product_{k=1..n} (x^(k^2) + 1 + 1/x^(k^2)). -/
noncomputable def P (n : ℕ) : LaurentPolynomial ℤ :=
  ∏ k ∈ Finset.Icc 1 n, (T ((k : ℤ) ^ 2) + 1 + T (-((k : ℤ) ^ 2)))

/-- A350249(n): the constant term of `P n`. -/
noncomputable def a (n : ℕ) : ℤ := AddMonoidAlgebra.coeff (P n) 0

/-- Kotesovec's conjecture: a(n) ~ sqrt(5) * 3^(n + 1/2) / (2*sqrt(Pi)*n^(5/2)). -/
theorem main :
    IsEquivalent atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => Real.sqrt 5 * (3 : ℝ) ^ ((n : ℝ) + 1 / 2) / (2 * Real.sqrt Real.pi * (n : ℝ) ^ ((5 : ℝ) / 2))) := by
  sorry

end OMA.S_oeis_a350249
