import Mathlib

/-!
# OEIS A307303: proper solutions of x^2 - 2 y^2 = -k (row 1 of the array)

Source: https://oeis.org/A307303
Credit: Sudharsan Rajendiran

A307303 is the triangle read by upwards antidiagonals of the array `A(n, k)`, the number of
families of proper solutions of the Pell equation `x^2 - D(n) y^2 = -k` (`k ≥ 1`), where
`D(n) = A000037(n)` is the `n`-th nonsquare; so `D(1) = 2`. Wolfdieter Lang conjectures that the
positions of the nonzero entries in row `n = 1` are given by A057126, the numbers `k` such that
`2` is a square mod `k`.

Every proper solution lies in a family, so `A(1, k) ≠ 0` iff `x^2 - 2 y^2 = -k` has a proper
solution. Proper means `gcd(x, y) = 1`. We state: for every `k ≥ 1`, the equation
`x^2 - 2 y^2 = -k` has an integer solution with `gcd(x, y) = 1` iff `2` is a square in `ZMod k`.
-/

namespace OMA.S_oeis_a307303

/-- `x^2 - 2 y^2 = -k` has a proper (coprime) integer solution. -/
def HasProperSol (k : ℕ) : Prop :=
  ∃ x y : ℤ, Int.gcd x y = 1 ∧ x ^ 2 - 2 * y ^ 2 = -(k : ℤ)

/-- A057126: `2` is a square mod `k`. -/
def TwoIsSquareMod (k : ℕ) : Prop := ∃ z : ZMod k, z ^ 2 = 2

theorem main : ∀ k : ℕ, 1 ≤ k → (HasProperSol k ↔ TwoIsSquareMod k) := by
  sorry

end OMA.S_oeis_a307303
