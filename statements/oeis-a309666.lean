import Mathlib

/-!
# OEIS A309666: least k whose sqrt has Fibonacci convergent denominators

Source: https://oeis.org/A309666
Credit: Sudharsan Rajendiran

A309666(n) (offset 1) is the least `k` such that the denominators of the continued fraction
convergents of `sqrt(k)` match the first `n` Fibonacci numbers `1, 1, 2, 3, 5, ...`.
Colin Barker conjectured (Aug 26 2019) the rational g.f.
`x*(2 + x + 4x^2 - 42x^3 - 15x^4 - 39x^5 + 100x^6 + x^7 - 61x^8 + 172x^9 + 31x^10 - 17x^11
+ 26x^12 - 2x^13 + x^14 - 2x^15) / ((1-x)(1+x)(1-3x+x^2)(1-x+x^2)(1-x-x^2)(1+x+2x^2-x^3+x^4)
(1+3x+8x^2+3x^3+x^4))` and the linear recurrence
`a(n) = a(n-1) + 21a(n-3) - 21a(n-4) - 50a(n-6) + 50a(n-7) - 86a(n-9) + 86a(n-10) - 13a(n-12)
+ 13a(n-13) + a(n-15) - a(n-16)` for `n > 16`. Both are stated here as a conjunction.

Conventions.
* The continued fraction `sqrt(k) = [c 0; c 1, c 2, ...]` is computed by the usual algorithm
  `r 0 = sqrt k`, `r (i+1) = 1 / fract (r i)`, `c i = floor (r i)`; the convergent denominators are
  `q 0 = 1`, `q 1 = c 1`, `q (i+2) = c (i+2) * q (i+1) + q i`. Matching the first `n` Fibonacci
  numbers means `q i = F(i+1)` for all `i < n`.
* Only non-squares `k` are considered (for a perfect square the expansion is finite); this matches
  the data `a(1) = 2` rather than `1`. We checked numerically that this definition reproduces the
  first 13 terms, and that the g.f. and the recurrence agree with all 35 listed terms.
* The g.f. is stated in `ℚ⟦X⟧` for `Sum_{n >= 1} a(n) x^n` (coefficient 0 set to 0), with the
  denominator multiplied across; the recurrence is stated in `ℤ` for all `n > 16`.
-/

namespace OMA.S_oeis_a309666

/-- The complete quotients of the continued fraction of `sqrt k`. -/
noncomputable def r (k : ℕ) : ℕ → ℝ
  | 0 => Real.sqrt k
  | i + 1 => (Int.fract (r k i))⁻¹

/-- The partial quotients of the continued fraction of `sqrt k`. -/
noncomputable def c (k i : ℕ) : ℤ := ⌊r k i⌋

/-- The denominators of the convergents of `sqrt k`. -/
noncomputable def q (k : ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => c k 1
  | i + 2 => c k (i + 2) * q k (i + 1) + q k i

/-- A309666(n): the least non-square `k` whose first `n` convergent denominators are
`F(1), ..., F(n)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | ¬ IsSquare k ∧ ∀ i < n, q k i = Nat.fib (i + 1)}

open PowerSeries in
theorem main :
    (PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - X) * (1 + X) * (1 - 3 * X + X ^ 2) * (1 - X + X ^ 2) * (1 - X - X ^ 2) *
          (1 + X + 2 * X ^ 2 - X ^ 3 + X ^ 4) * (1 + 3 * X + 8 * X ^ 2 + 3 * X ^ 3 + X ^ 4)) =
      X * (2 + X + 4 * X ^ 2 - 42 * X ^ 3 - 15 * X ^ 4 - 39 * X ^ 5 + 100 * X ^ 6 + X ^ 7
        - 61 * X ^ 8 + 172 * X ^ 9 + 31 * X ^ 10 - 17 * X ^ 11 + 26 * X ^ 12 - 2 * X ^ 13
        + X ^ 14 - 2 * X ^ 15)) ∧
    (∀ n : ℕ, 16 < n →
      (a n : ℤ) = a (n - 1) + 21 * a (n - 3) - 21 * a (n - 4) - 50 * a (n - 6)
        + 50 * a (n - 7) - 86 * a (n - 9) + 86 * a (n - 10) - 13 * a (n - 12)
        + 13 * a (n - 13) + a (n - 15) - a (n - 16)) := by
  sorry

end OMA.S_oeis_a309666
