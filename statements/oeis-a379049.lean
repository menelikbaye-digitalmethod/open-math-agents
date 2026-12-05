import Mathlib

/-!
# OEIS A379049: balanced-ternary prime products

Source: https://oeis.org/A379049
Credit: Sudharsan Rajendiran

Write `n ≥ 0` in balanced ternary with digits `1, 0, T` (`T = -1`), the `i`-th digit (`i ≥ 1`,
from the least significant end) being paired with `prime(i)`. A379049(n) is `P + Q`, where `P` is
the product of the primes paired with digits `1` and `Q` is the product of the primes paired with
digits `T` (empty products are `1`, so `a(0) = 2`). The OEIS entry conjectures that every positive
integer greater than `1` appears in the sequence at least once; we state exactly this.

Conventions: `g fuel k n` returns `(P, Q)` for the balanced-ternary digits of `n`, the least
significant one paired with the prime `Nat.nth Nat.Prime k` (so `k = 0` gives `2`). The digit is
`n % 3` (`2` meaning `T`); the remaining number is `n / 3`, or `(n + 1) / 3` after a digit `T`.
Since that remaining number is smaller than `n` when `n > 0`, fuel `n + 1` suffices.
-/

namespace OMA.S_oeis_a379049

/-- `(P, Q)`: products of the primes paired with the digits `1` and `T` of `n` in balanced
ternary, the least significant digit paired with `Nat.nth Nat.Prime k`. -/
noncomputable def g : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (1, 1)
  | fuel + 1, k, n =>
    if n = 0 then (1, 1)
    else if n % 3 = 0 then g fuel (k + 1) (n / 3)
    else if n % 3 = 1 then
      ((g fuel (k + 1) (n / 3)).1 * Nat.nth Nat.Prime k, (g fuel (k + 1) (n / 3)).2)
    else ((g fuel (k + 1) ((n + 1) / 3)).1, (g fuel (k + 1) ((n + 1) / 3)).2 * Nat.nth Nat.Prime k)

/-- A379049(n) for `n ≥ 0`. -/
noncomputable def a (n : ℕ) : ℕ := (g (n + 1) 0 n).1 + (g (n + 1) 0 n).2

theorem main : ∀ m : ℕ, 2 ≤ m → ∃ n : ℕ, a n = m := by
  sorry

end OMA.S_oeis_a379049
