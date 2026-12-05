import Mathlib

/-!
# OEIS A221471: integers n such that n^2 is the difference of two Lucas numbers

Source: https://oeis.org/A221471
Credit: Sudharsan Rajendiran

A221471 (offset 1) lists the nonnegative integers `m` such that `m^2 = L(i) - L(j)` for some Lucas
numbers `L(i), L(j)` (A000032, `L(0) = 2, L(1) = 1`): `0, 1, 2, 3, 4, 5, 6, 11, 14, 29, ...`.
Colin Barker conjectured (Feb 17 2013) that `a(n) = 3 a(n-1) - a(n-2) = A002878(n-8)` for `n > 13`,
where `A002878(k) = L(2k+1)`, and the g.f.
`x^2 (28x^11 - 66x^10 - 16x^9 - 2x^8 - 13x^7 - 2x^6 - 5x^5 - 4x^4 - 3x^3 - 2x^2 - x + 1)/(x^2 - 3x + 1)`.
We state all three: the recurrence and the closed form over `ℤ` for `n > 13`, and the g.f. as an
identity of formal power series over `ℚ` with the denominator multiplied across; the series is
`Sum_{n>=1} a(n) x^n` (coefficient `0` at `n = 0`).

Conventions: `a n` is the `n`-th (1-indexed) element of the set, via `Nat.nth` (0-indexed, hence
the shift by one); the indices `i, j` range over all of `ℕ`.
-/

namespace OMA.S_oeis_a221471

/-- The Lucas numbers A000032: `L 0 = 2`, `L 1 = 1`, `L (n+2) = L (n+1) + L n`. -/
def L : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n + 2 => L (n + 1) + L n

/-- A221471(n): the `n`-th (1-indexed) nonnegative integer `m` such that `m^2` is the difference
of two Lucas numbers. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth (fun m : ℕ => ∃ i j : ℕ, (m : ℤ) ^ 2 = L i - L j) (n - 1)

open PowerSeries in
theorem main :
    (∀ n : ℕ, 13 < n → (a n : ℤ) = 3 * a (n - 1) - a (n - 2)) ∧
    (∀ n : ℕ, 13 < n → (a n : ℤ) = L (2 * (n - 8) + 1)) ∧
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (X ^ 2 - 3 * X + 1) =
      X ^ 2 * (28 * X ^ 11 - 66 * X ^ 10 - 16 * X ^ 9 - 2 * X ^ 8 - 13 * X ^ 7 - 2 * X ^ 6 -
        5 * X ^ 5 - 4 * X ^ 4 - 3 * X ^ 3 - 2 * X ^ 2 - X + 1) := by
  sorry

end OMA.S_oeis_a221471
