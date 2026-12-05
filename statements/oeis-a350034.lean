import Mathlib

/-!
# OEIS A350034: the 5x+1 map with division by gcd(n, 6)

Source: https://oeis.org/A350034
Credit: Sudharsan Rajendiran

A350034(n) = `n / gcd(n, 6)` if `gcd(n, 6) > 1`, and `5n + 1` otherwise (offset 0). The 5x+1
problem: start with any number `n`; if `gcd(n, 6) > 1`, divide it by `gcd(n, 6)`, otherwise multiply
it by 5 and add 1. The OEIS entry states the conjecture that one always reaches 1. We state: for
every `n ≥ 1` some iterate of `a` at `n` equals 1 (for `n = 0` the map stays at 0).

Conventions: iteration is `a^[k] n` (`Nat.iterate`), `k ≥ 0`.
-/

namespace OMA.S_oeis_a350034

/-- A350034(n): `n / gcd(n, 6)` if `gcd(n, 6) > 1`, else `5n + 1`. -/
def a (n : ℕ) : ℕ := if 1 < Nat.gcd n 6 then n / Nat.gcd n 6 else 5 * n + 1

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, a^[k] n = 1 := by
  sorry

end OMA.S_oeis_a350034
