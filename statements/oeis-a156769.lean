import Mathlib

/-!
# OEIS A156769: denominator(2^(2n-2)/(2n-1)!)

Source: https://oeis.org/A156769
Credit: Sudharsan Rajendiran

A156769(n) = denominator(2^(2n-2)/(2n-1)!) (offset 1): 1, 3, 15, 315, 2835, ... Its resemblance to
the denominators A036279 of the Taylor series for `tan(x)` led Johannes W. Meijer (May 24 2009) to
the conjecture `A156769(n) = A036279(n) * A089170(n-1)`. We state this conjecture for `n ≥ 1`.

Conventions (formulas from the entries): `A036279(n)` is the denominator of
`(-1)^(n-1) 2^(2n) (2^(2n) - 1) B(2n)/(2n)!`, and `A089170(n-1) = c(n)` with
`c(n) = numerator((4^n - 1) B(2n)/n) / numerator((4^n - 1) B(2n)/(2n)!)` (C. Ronaldo's formula in
A089170), where `B = bernoulli`. Numerators are `Rat.num` and denominators `Rat.den` of rationals
in lowest terms; the identity is stated in `ℚ`.
-/

namespace OMA.S_oeis_a156769

/-- A156769(n) = denominator(2^(2n-2)/(2n-1)!). -/
def a (n : ℕ) : ℕ := ((2 : ℚ) ^ (2 * n - 2) / ((2 * n - 1).factorial : ℚ)).den

/-- A036279(n): denominators of the Taylor coefficients of `tan(x)`. -/
def A036279 (n : ℕ) : ℕ :=
  ((-1 : ℚ) ^ (n - 1) * 2 ^ (2 * n) * (2 ^ (2 * n) - 1) * bernoulli (2 * n) /
    ((2 * n).factorial : ℚ)).den

/-- A089170(n-1), as a rational number. -/
def c (n : ℕ) : ℚ :=
  (((4 : ℚ) ^ n - 1) * bernoulli (2 * n) / n).num /
    (((4 : ℚ) ^ n - 1) * bernoulli (2 * n) / ((2 * n).factorial : ℚ)).num

theorem main : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (A036279 n : ℚ) * c n := by
  sorry

end OMA.S_oeis_a156769
