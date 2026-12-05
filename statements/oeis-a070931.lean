import Mathlib

/-!
# OEIS A070931: least nonnegative x^3 - k^2 equals least nonnegative x^2 - k^3

Source: https://oeis.org/A070931
Credit: Sudharsan Rajendiran

A070931 lists the numbers `k` such that the smallest integer value `≥ 0` of the form `x^3 - k^2`
equals the smallest integer value `≥ 0` of the form `x^2 - k^3` (equivalently
`⌈k^(2/3)⌉^3 - k^2 = ⌈k^(3/2)⌉^2 - k^3`), offset 1: `1, 64, 68, 120, 729, 4096, ...`.
Colin Barker conjectured (Jun 2017) the g.f.
`x(1 + 57x - 359x^2 + 953x^3 - 888x^4 + 1352x^5 - 895x^6 + 1001x^7 - 771x^8 + 325x^9 - 56x^10)/(1 - x)^7`
and the recurrence `a(n) = 7a(n-1) - 21a(n-2) + 35a(n-3) - 35a(n-4) + 21a(n-5) - 7a(n-6) + a(n-7)`
for `n > 11`. We state both, the g.f. as an identity of formal power series over `ℚ` with the
denominator multiplied across; since the offset is 1, the coefficient of `x^0` is taken to be `0`.

Conventions: the sequence consists of positive integers `k` (as in the PARI program, which starts
at `1`); `x` ranges over all integers; `a n` is the `n`-th such `k` in increasing order (`n ≥ 1`),
i.e. `Nat.nth P (n - 1)`.
-/

namespace OMA.S_oeis_a070931

/-- The smallest integer value `≥ 0` of the form `x^3 - k^2` with `x` an integer. -/
noncomputable def minCube (k : ℕ) : ℕ :=
  sInf {v : ℕ | ∃ x : ℤ, x ^ 3 - (k : ℤ) ^ 2 = v}

/-- The smallest integer value `≥ 0` of the form `x^2 - k^3` with `x` an integer. -/
noncomputable def minSquare (k : ℕ) : ℕ :=
  sInf {v : ℕ | ∃ x : ℤ, x ^ 2 - (k : ℤ) ^ 3 = v}

/-- The defining property of the terms of A070931. -/
def P (k : ℕ) : Prop := 1 ≤ k ∧ minCube k = minSquare k

/-- A070931(n), for `n ≥ 1`: the `n`-th positive integer `k` with `minCube k = minSquare k`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

open PowerSeries in
theorem main :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 7 =
        X * (1 + 57 * X - 359 * X ^ 2 + 953 * X ^ 3 - 888 * X ^ 4 + 1352 * X ^ 5 - 895 * X ^ 6 +
          1001 * X ^ 7 - 771 * X ^ 8 + 325 * X ^ 9 - 56 * X ^ 10) ∧
      ∀ n > 11, (a n : ℤ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) +
        21 * a (n - 5) - 7 * a (n - 6) + a (n - 7) := by
  sorry

end OMA.S_oeis_a070931
