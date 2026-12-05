import Mathlib

/-!
# A160474: The Zeta triangle coefficient recurrence

Source: https://oeis.org/A160474 (Johannes W. Meijer).
Credit: @mythintios.
The statement formalizes the coefficient recurrence in the FORMULA section.

Use `X = z²`. The correction polynomial is specified by a sum of products
of the generating-function factors, with one summand for each Bernoulli
constant input. Its definition uses no recurrence on triangle entries.
The normalization uses A160478, and the multiplier is the successive ratio
of A160476 values as specified in A160479.
-/

namespace OMA.S_oeis_a160474

open Polynomial

noncomputable section

/-- A008955 in polynomial form, with roots `1², …, r²`. -/
def central (r : ℕ) : ℚ[X] :=
  ∏ k ∈ Finset.range r, (X - C (((k + 1 : ℕ) : ℚ) ^ 2))

/-- The Bernoulli transform Omega from the first OEIS Maple program. -/
def omegaValue (r : ℕ) : ℚ :=
  (∑ j ∈ Finset.range r, (central (r - 1)).coeff j *
    (-_root_.bernoulli (2 * (j + 1)) / (2 * (j + 1) : ℚ))) / (2 * r - 1).factorial

def stepScale (r : ℕ) : ℚ :=
  2 / ((2 * (r : ℚ) + 1) * r)

/-- The constant input Zc in the first OEIS Maple program. -/
def constantInput (r : ℕ) : ℚ :=
  stepScale r * 2 ^ (2 * r - 1) * omegaValue r

/-- Least common multiple in the positive rationals, using a shared denominator. -/
def rationalLcm (x y : ℚ) : ℚ :=
  ((x.num.natAbs * y.den).lcm (y.num.natAbs * x.den) : ℚ) / (x.den * y.den : ℚ)

/-- A160478's `p(n)` with index `r = n - 1`. -/
def rowDenominator : ℕ → ℚ
  | 0 => 1
  | 1 => (constantInput 1).den
  | r + 2 => rationalLcm
      (rowDenominator (r + 1) * (((r : ℚ) + 2) * (2 * r + 5) / 2))
      (constantInput (r + 2)).den

/-- ZETA(z;n) in the variable `X = z²` and with `r = n - 1`. -/
def zetaPolynomial (r : ℕ) : ℚ[X] :=
  C (rowDenominator r) * ∑ j ∈ Finset.Icc 1 r,
    C (constantInput j) * ∏ k ∈ Finset.Ioc j r,
      (C (stepScale k) * (X - C ((k : ℚ) ^ 2)))

/-- The entry ZETA(n,m) is the coefficient of `z^(2m-2)`. -/
def zeta (n m : ℕ) : ℚ :=
  (zetaPolynomial (n - 1)).coeff (m - 1)

/-- A160476 expressed in terms of A160478 via the formula in A160478. -/
def a160476 (n : ℕ) : ℚ :=
  rowDenominator (n - 1) * (2 : ℚ) ^ (2 * n - 3) / (3 * (2 * n - 1).factorial)

def zl (n : ℕ) : ℚ :=
  a160476 n / a160476 (n - 1)

theorem main : ∀ n m : ℕ, 3 ≤ n → 2 ≤ m →
    zeta n m = zl n *
      (zeta (n - 1) (m - 1) - ((n - 1 : ℕ) : ℚ) ^ 2 * zeta (n - 1) m) := by
  sorry

end

end OMA.S_oeis_a160474
