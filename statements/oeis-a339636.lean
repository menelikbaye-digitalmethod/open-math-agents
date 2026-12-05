import Mathlib

/-!
# OEIS A339636: integers not representable as a quotient of two Cantor numbers

Source: https://oeis.org/A339636
Credit: Sudharsan Rajendiran

The Cantor numbers (A005823) are the natural numbers whose base-3 expansion contains no digit `1`.
A339636 lists sporadic integers `n ≡ 1 (mod 3)` that are not the quotient of two nonzero Cantor
numbers. The entry conjectures that every number of the form `23 * 3^(4k+3) - 20` (for `k ≥ 0`) is
not representable as such a quotient. We state: for every `k`, there are no nonzero Cantor numbers
`x`, `y` with `x = (23 * 3^(4k+3) - 20) * y`.

Conventions: a Cantor number is `x : ℕ` with `1 ∉ Nat.digits 3 x` (so `0` is a Cantor number, but
both numbers in the quotient are required to be nonzero; since `23 * 3^(4k+3) - 20 > 0`, it suffices
to require `y ≠ 0`). The subtraction is in `ℕ` and exact since `23 * 3^(4k+3) ≥ 621`.
-/

namespace OMA.S_oeis_a339636

/-- A Cantor number: a natural number whose base-3 digits are all `0` or `2`. -/
def IsCantor (x : ℕ) : Prop := 1 ∉ Nat.digits 3 x

theorem main :
    ∀ k : ℕ, ¬ ∃ x y : ℕ, y ≠ 0 ∧ IsCantor x ∧ IsCantor y ∧
      x = (23 * 3 ^ (4 * k + 3) - 20) * y := by
  sorry

end OMA.S_oeis_a339636
