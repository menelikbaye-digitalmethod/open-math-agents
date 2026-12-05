import Mathlib

/-!
# OEIS A338193: e.g.f. with A = 1 + Integral (x/A)' / (x/A^2)' dx, and Kurkov's triangle

Source: https://oeis.org/A338193
Credit: Sudharsan Rajendiran

A338193 (offset 0) has e.g.f. `A(x)` satisfying `A(x) = 1 + Integral (x/A(x))' / (x/A(x)^2)' dx`.
Mikhail Kurkov conjectured (Oct 2024) that `a(n) = f(0, n-1)` for `n > 0` (with `a(0) = 1`), where
`f(n, 0) = 1` for `n ≥ 0`, `f(0, m) = f(0, m-1) + m f(1, m-1)` for `m > 0`, and
`f(n, m) = f(n-1, m) + m (f(n, m-1) + f(n+1, m-1))` for `n > 0, m > 0`.

Conventions: the defining equation is equivalent (for power series with `A(0) = 1`) to
`A(0) = 1` and `A' (x/A^2)' = (x/A)'`; since `(x/A)' = (A - x A')/A^2` and
`(x/A^2)' = (A - 2x A')/A^3`, after clearing the unit denominators this is the polynomial
differential equation `A' A - 2 x A'^2 = A^2 - x A A'`, which determines all coefficients of `A`
from `A(0) = 1`. We state the conjecture for every power series `A` over `ℚ` with constant
coefficient `1` satisfying that equation: `n! [x^n] A = f(0, n-1)` for all `n > 0`.
-/

namespace OMA.S_oeis_a338193

/-- Kurkov's triangle `f(n, m)`. -/
def f : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, m + 1 => f 0 m + (m + 1) * f 1 m
  | n + 1, m + 1 => f n (m + 1) + (m + 1) * (f (n + 1) m + f (n + 2) m)
termination_by n m => (m, n)

open PowerSeries in
theorem main :
    ∀ A : PowerSeries ℚ, constantCoeff A = 1 →
      derivative ℚ A * A - 2 * X * (derivative ℚ A) ^ 2 = A ^ 2 - X * A * derivative ℚ A →
      ∀ n : ℕ, 0 < n → coeff n A * (n.factorial : ℚ) = f 0 (n - 1) := by
  sorry

end OMA.S_oeis_a338193
