import Mathlib

/-!
# OEIS A322043: Zero coefficients of Product_{m >= 1} (1 - x^m)^15

Source: https://oeis.org/A322043
Credit: Sudharsan Rajendiran

A322043 (offset 1) lists the numbers `k` such that the coefficient of `x^k` in the expansion of
`Product_{m ≥ 1} (1 - x^m)^15` is zero (data: 53, 482, 1340, 2627, 4343, ...). Colin Barker
conjectured (Dec 07 2018): g.f. `x (53 + 323x + 53x^2) / (1 - x)^3`;
`a(n) = (429n^2 - 429n + 106)/2`; `a(n) = 3a(n-1) - 3a(n-2) + a(n-3)` for `n > 3`. After these,
Stefano Spezia conjectured the e.g.f. `(1/2) exp(x) (106 + 858x + 429x^2)`.

Conventions: the coefficient of `x^k` in the infinite product equals that of the finite product
over `m ≤ k` (each factor with `m > k` is `1` modulo `x^(k+1)`), computed in `ℤ⟦X⟧`.
`a n = Nat.nth Z (n - 1)` for `n ≥ 1`. The g.f. uses `mk fun n => if n = 0 then 0 else a n`
over `ℚ`, with the denominator multiplied across; the closed form is stated as
`2 a(n) = 429n^2 - 429n + 106` in `ℤ`. The e.g.f. `Sum_{n ≥ 0} b(n) x^n / n!` is read with the
offset-0 indexing used by its author, `b(n) = a(n+1)` (as the constant term `53 = a(1)` shows).
-/

namespace OMA.S_oeis_a322043

open PowerSeries

/-- The coefficient of `x^k` in `Product_{m ≥ 1} (1 - x^m)^15` is zero. -/
def Z (k : ℕ) : Prop :=
  coeff k (∏ m ∈ Finset.Icc 1 k, ((1 : PowerSeries ℤ) - X ^ m) ^ 15) = 0

/-- A322043(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth Z (n - 1)

theorem main :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 3 =
        X * (53 + 323 * X + 53 * X ^ 2) ∧
      (∀ n : ℕ, 1 ≤ n → 2 * (a n : ℤ) = 429 * n ^ 2 - 429 * n + 106) ∧
      (∀ n : ℕ, 3 < n → (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)) ∧
      PowerSeries.mk (fun n => (a (n + 1) : ℚ) / (n.factorial : ℚ)) =
        PowerSeries.C (1 / 2 : ℚ) * exp ℚ * (106 + 858 * X + 429 * X ^ 2) := by
  sorry

end OMA.S_oeis_a322043
