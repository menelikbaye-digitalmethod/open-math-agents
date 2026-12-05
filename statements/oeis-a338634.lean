import Mathlib

/-!
# A338634: for n > 0, a(n) is odd iff n is a power of 2

Source: https://oeis.org/A338634
Credit: @ivillar

Status: open conjecture (Paul D. Hanna, Nov 04 2020), as listed in the entry.

A338634 (offset 0, Paul D. Hanna, Nov 04 2020): G.f. A(x) satisfies:
1 = A(x) - x/(A(x) - 2^4*x/(A(x) - 3^4*x/(A(x) - 4^4*x/(A(x) - 5^4*x/(A(x) - 6^4*x/(A(x) - ...)))))),
a continued fraction relation; data 1, 1, 15, 1490, 472475, 367254494, ...

Formula section of the entry: For n > 0, a(n) is odd iff n is a power of 2 (conjecture).

Formalization notes:
* The continued fraction is expressed through its tails: R(k) stands for
  1/(A(x) - (k+2)^4 x/(A(x) - (k+3)^4 x/(...))), so that R(k) * (A(x) - (k+2)^4 x R(k+1)) = 1 for
  every k >= 0, and the relation of the entry reads 1 = A(x) - x R(0), that is A(x) - 1 = x R(0).
  The tails have constant term 1, so they are invertible integer power series; the coefficient of
  x^m in R(k) is determined by those of lower order in R(k+1) and A, and the coefficient of x^m
  in A by those of lower order in R(0), so these relations determine A (and the R(k)) uniquely:
  the hypotheses say exactly that A is the g.f. of A338634, which has integer coefficients.
* `main` is the conjecture: for every n > 0, a(n) is odd if and only if n = 2^k for some k >= 0.
-/

namespace OMA.S_oeis_a338634

open PowerSeries

/-- Hanna's conjecture: for n > 0, a(n) is odd exactly when n is a power of 2. -/
theorem main :
    ∀ A : PowerSeries ℤ, constantCoeff A = 1 →
      (∃ R : ℕ → PowerSeries ℤ, A - 1 = X * R 0 ∧
        ∀ k : ℕ, R k * (A - C (((k : ℤ) + 2) ^ 4) * X * R (k + 1)) = 1) →
      ∀ n : ℕ, 0 < n → (Odd (coeff n A) ↔ ∃ k : ℕ, n = 2 ^ k) := by
  sorry

end OMA.S_oeis_a338634
