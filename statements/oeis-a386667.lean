import Mathlib

/-!
# A386667: G.f. A(x) satisfies: A(x)^2 = A( (x + 4*A(x)^2)^2 ).

Source: https://oeis.org/A386667
Credit: @Squee451

Data (offset 1): 1, 4, 34, 360, 4271, 54292, 723030, 9957288, 140645083, 2026330944, ...

Conjecture (in the entry's comments; the entry is by Paul D. Hanna, Sep 08 2025):
[x^(2^n-2^k)] (x/A(x))^(2^n) = 0 for k = 0..n-2 and n >= 2.
(For n = 2 this says that the coefficient of x^3 in (x/A(x))^4 is 0; the coefficient of x^2, the
excluded case k = n-1, is 24.)

Conventions.
* `A` is a formal power series over ℚ with `A(0) = 0` and leading term `x` (the data start with
  a(1) = 1), satisfying the functional equation, where the right-hand side is formal substitution
  (`PowerSeries.subst`) of a series with constant term 0. These conditions determine `A`; the
  statement is made for every such series.
* `x/A(x)` is the power series `h` with `h * A = x`; it exists and is unique because `A = x * U`
  with `U` of constant term 1.
* The range "k = 0..n-2, n >= 2" is written `k + 2 ≤ n`, and `[x^m] F` is `coeff m F`.
-/

namespace OMA.S_oeis_a386667

open PowerSeries in
theorem main : ∀ A h : PowerSeries ℚ,
    constantCoeff A = 0 → coeff 1 A = 1 →
    A ^ 2 = subst ((X + 4 * A ^ 2) ^ 2) A →
    h * A = X →
    ∀ n k : ℕ, k + 2 ≤ n → coeff (2 ^ n - 2 ^ k) (h ^ 2 ^ n) = 0 := by
  sorry

end OMA.S_oeis_a386667
