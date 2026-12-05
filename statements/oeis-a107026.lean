import Mathlib

/-!
# A107026: Mathar's recurrences for the row sums of the inverse of the Riordan array (1/(1+x), x/(1+x)^4)

Source: https://oeis.org/A107026
Credit: @ivillar

Status: open conjecture (R. J. Mathar, Feb 20 2015)

A107026 (offset 0): row sums of the inverse of the Riordan array (1/(1+x), x/(1+x)^4);
data 1, 2, 10, 62, 426, 3112, 23686, 185684, 1488554, 12144248, 100489320, ...

Conjectures (R. J. Mathar, Feb 20 2015), two D-finite recurrences:
+189*n*(3*n-1)*(3*n-2)*a(n) +72*(-1034*n^3+3098*n^2-3754*n+1655)*a(n-1)
+384*(2700*n^3-12828*n^2+20426*n-10785)*a(n-2) +4096*(-1066*n^3+6666*n^2-12950*n+7365)*a(n-3)
-65536*(4*n-15)*(2*n-7)*(4*n-13)*a(n-4) = 0, and
3*n*(3*n-1)*(3*n-2)*(22*n^2-62*n+43)*a(n) +8*(-1892*n^5+8280*n^4-13330*n^3+9660*n^2-3048*n+315)*a(n-1)
+128*(4*n-7)*(2*n-3)*(4*n-5)*(22*n^2-18*n+3)*a(n-2) = 0.

Formalization: the inverse of a Riordan array (d(x), h(x)) is (1/d(F(x)), F(x)), where F is the compositional
inverse of h. Here h = x/(1+x)^4, so F = x*(1+F)^4, i.e. F = T - 1 with T = 1 + x*T^4 the g.f. of A002293,
and the inverse is (T, T - 1). Its row sums have g.f. T/(1 - (T - 1)) = T/(2 - T); this is the entry's
formula G.f.: g/(2-g) where g = 1+x*g^4 (S. Manyama, Nov 08 2025), equivalently the entry's
G.f.: A(x) = y satisfies (2y)^4*x - (y+1)^3*(y-1) = 0. So T ranges over formal power series over ℚ with
T = 1 + X*T^4 (this equation determines T), G is determined by G*(2 - T) = T (2 - T has constant term 1),
and a(n) = [x^n] G. `main` states both recurrences, the first for n ≥ 4 and the second for n ≥ 2, the
first n at which all of their terms are defined (both hold there on the data).
-/

namespace OMA.S_oeis_a107026

open PowerSeries

/-- Both of Mathar's conjectured recurrences for A107026: the first for `n ≥ 4`, the second for `n ≥ 2`. -/
theorem main : ∀ T G : ℚ⟦X⟧, T = 1 + X * T ^ 4 → G * (2 - T) = T →
    (∀ n : ℕ, 4 ≤ n →
      189 * (n : ℚ) * (3 * (n : ℚ) - 1) * (3 * (n : ℚ) - 2) * coeff n G +
        72 * (-1034 * (n : ℚ) ^ 3 + 3098 * (n : ℚ) ^ 2 - 3754 * (n : ℚ) + 1655) * coeff (n - 1) G +
        384 * (2700 * (n : ℚ) ^ 3 - 12828 * (n : ℚ) ^ 2 + 20426 * (n : ℚ) - 10785) * coeff (n - 2) G +
        4096 * (-1066 * (n : ℚ) ^ 3 + 6666 * (n : ℚ) ^ 2 - 12950 * (n : ℚ) + 7365) * coeff (n - 3) G -
        65536 * (4 * (n : ℚ) - 15) * (2 * (n : ℚ) - 7) * (4 * (n : ℚ) - 13) * coeff (n - 4) G = 0) ∧
    (∀ n : ℕ, 2 ≤ n →
      3 * (n : ℚ) * (3 * (n : ℚ) - 1) * (3 * (n : ℚ) - 2) * (22 * (n : ℚ) ^ 2 - 62 * (n : ℚ) + 43) * coeff n G +
        8 * (-1892 * (n : ℚ) ^ 5 + 8280 * (n : ℚ) ^ 4 - 13330 * (n : ℚ) ^ 3 + 9660 * (n : ℚ) ^ 2 - 3048 * (n : ℚ) + 315) *
          coeff (n - 1) G +
        128 * (4 * (n : ℚ) - 7) * (2 * (n : ℚ) - 3) * (4 * (n : ℚ) - 5) * (22 * (n : ℚ) ^ 2 - 18 * (n : ℚ) + 3) * coeff (n - 2) G = 0) := by
  sorry

end OMA.S_oeis_a107026
