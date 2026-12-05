import Mathlib

/-!
# OEIS A046232: cubes which are palindromes in base 4

Source: https://oeis.org/A046232
Credit: Sudharsan Rajendiran

A046232 lists, in increasing order, the cubes whose base-4 representation is a palindrome (offset 1,
so `a(1) = 0`, `a(2) = 1`, `a(3) = 125`). The OEIS entry states that it seems that
`a(n+2) = 64^n + 3*16^n + 3*4^n + 1` for `n > 0`, and Stefano Spezia conjectured (Jul 2022) the g.f.
`x^2 (1 + 40x - 4284x^2 + 30080x^3 - 28672x^4)/((1 - x)(1 - 4x)(1 - 16x)(1 - 64x))`. We state both:
the closed form for `n > 0`, and the g.f. as an identity of formal power series over `ℤ` with the
denominator multiplied across, the series being `Sum_{n>=1} a(n) x^n` (coefficient `0` at `n = 0`).

Conventions: `m` is a base-4 palindrome when `(Nat.digits 4 m).reverse = Nat.digits 4 m` (so `0`,
with empty digit list, counts, as in the data); `a n` is the `n`-th such cube counting from `n = 1`,
i.e. `Nat.nth P (n - 1)`.
-/

namespace OMA.S_oeis_a046232

/-- `m` is a cube whose base-4 representation is a palindrome. -/
def P (m : ℕ) : Prop := (∃ k : ℕ, m = k ^ 3) ∧ (Nat.digits 4 m).reverse = Nat.digits 4 m

/-- A046232(n) for `n ≥ 1`: the `n`-th cube (in increasing order) that is a base-4 palindrome. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

open PowerSeries in
theorem main :
    (∀ n : ℕ, 0 < n → a (n + 2) = 64 ^ n + 3 * 16 ^ n + 3 * 4 ^ n + 1) ∧
    (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        ((1 - X) * (1 - 4 * X) * (1 - 16 * X) * (1 - 64 * X)) =
      X ^ 2 * (1 + 40 * X - 4284 * X ^ 2 + 30080 * X ^ 3 - 28672 * X ^ 4) := by
  sorry

end OMA.S_oeis_a046232
