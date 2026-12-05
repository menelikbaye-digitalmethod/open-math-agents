import Mathlib

/-!
# OEIS A375089: Number of positive integers with Pisano period equal to 2n

Source: https://oeis.org/A375089
Credit: Sudharsan Rajendiran

A375089(n) is the number of positive integers `m` whose Pisano period `pi(m)` (the period of the
Fibonacci numbers modulo `m`) equals `2n`; offset 1, data `0, 0, 1, 1, 1, 1, 1, 2, 3, 2, 1, 10, ...`.
O. Lippard and B. G. Benfield (Jul 2024) conjectured:
1. if `n = 12 * 5^j` (`j >= 0`), then `a(n) > a(m)` for all `m < n` (records);
2. every natural number appears in the sequence.
Both are stated, as a conjunction.

Conventions: `pi(m)` is the least `k > 0` with `F(k) == 0` and `F(k+1) == 1 (mod m)` (Mathlib
`Nat.fib`), so `pi(1) = 1`; it exists for every `m > 0`. The count is `Set.ncard` of the set of
`m > 0` with `pi(m) = 2n` (this set is finite since such `m` divide `F(2n)`, and it is the
OEIS value). Indices `m` in Conjecture 1 range over `1 <= m < n`; natural numbers include `0`
(`a(1) = 0`).
-/

namespace OMA.S_oeis_a375089

/-- The Pisano period of `m`: least `k > 0` with `F(k) == 0` and `F(k+1) == 1 (mod m)`. -/
noncomputable def pisano (m : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ Nat.fib k ≡ 0 [MOD m] ∧ Nat.fib (k + 1) ≡ 1 [MOD m]}

/-- A375089(n): the number of positive integers with Pisano period `2n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {m : ℕ | 0 < m ∧ pisano m = 2 * n}

theorem main :
    (∀ j : ℕ, ∀ m : ℕ, 1 ≤ m → m < 12 * 5 ^ j → a m < a (12 * 5 ^ j)) ∧
    (∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = k) := by
  sorry

end OMA.S_oeis_a375089
