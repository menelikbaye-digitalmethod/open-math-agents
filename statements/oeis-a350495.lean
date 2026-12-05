import Mathlib

/-!
# OEIS A350495: constant term of Product_{k=1..n} (x^(k^2) + 1/x^(k^2))^2

Source: https://oeis.org/A350495 (OEIS Foundation, CC BY-SA 4.0).

Entry: a(n) is the constant term in expansion of Product_{k=1..n} (x^(k^2) + 1/x^(k^2))^2
(offset 0; data 1, 2, 4, 8, 16, 40, 88, 222, 570, ...).

Conjecture (Vaclav Kotesovec, Feb 05 2022): a(n) ~ sqrt(5) * 4^n / (sqrt(Pi) * n^(5/2)).

Formalization notes:
* The product is taken in the Laurent polynomials `LaurentPolynomial ℤ`, where
  `T m` is x^m for m : ℤ, and a(n) is its coefficient of x^0 (`AddMonoidAlgebra.coeff _ 0`).
* `~` is `Asymptotics.IsEquivalent` as n → ∞.
-/

namespace OMA.S_oeis_a350495

open LaurentPolynomial Filter Asymptotics

/-- The product Product_{k=1..n} (x^(k^2) + 1/x^(k^2))^2. -/
noncomputable def P (n : ℕ) : LaurentPolynomial ℤ :=
  ∏ k ∈ Finset.Icc 1 n, (T ((k : ℤ) ^ 2) + T (-((k : ℤ) ^ 2))) ^ 2

/-- A350495(n): the constant term of `P n`. -/
noncomputable def a (n : ℕ) : ℤ := AddMonoidAlgebra.coeff (P n) 0

/-- Kotesovec's conjecture: a(n) ~ sqrt(5) * 4^n / (sqrt(Pi) * n^(5/2)). -/
theorem main :
    IsEquivalent atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => Real.sqrt 5 * (4 : ℝ) ^ n / (Real.sqrt Real.pi * (n : ℝ) ^ ((5 : ℝ) / 2))) := by
  sorry

end OMA.S_oeis_a350495
