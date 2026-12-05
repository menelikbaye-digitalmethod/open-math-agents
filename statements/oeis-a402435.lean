import Mathlib

/-!
# OEIS A402435: a conjecture about the 2-adic valuation of A386381

Source: https://oeis.org/A402435
Credit: Sudharsan Rajendiran

A402435(n) (offset 0) is defined by its Maple function: for odd `n` it is `1` plus the number of
ones in the binary expansion of `n`; for even `n`, with `r = n mod 16`, it is `3` if `r` is
`0, 2, 8` or `10` (except `a(0) = 1`), `2` if `r` is `4` or `12`, `0` if `r = 6`, and `1` otherwise
(`r = 14`). The entry conjectures that `a(n) = n + 1 - valuation_2(A386381(n))` for `n ≥ 1`, where
A386381 (factorial-weighted convolution of the Euler zig-zag numbers) is the main diagonal
`A386381(n) = T(n, n)` of the triangle with `T(n, 0) = 0^n`, `T(n, 1) = T(n-1, n-1)` and
`T(n, k) = T(n, k-1) + (n - 2) T(n-1, n-k)` (Peter Luschny's Maple program).

Conventions: the triangle is computed in `ℕ`; the factor `n - 2` is only used with `2 ≤ k ≤ n`,
so it is never truncated, and the junk values `T(0, k) = 0` for `k ≥ 1` are never reached from the
diagonal. The binary digit sum is `(Nat.digits 2 n).sum`, the 2-adic valuation is `padicValNat 2`,
and the identity is stated in `ℤ`.
-/

namespace OMA.S_oeis_a402435

/-- The triangle `T(n, k)` whose main diagonal is A386381. -/
def T : ℕ → ℕ → ℕ
  | n, 0 => if n = 0 then 1 else 0
  | 0, _ + 1 => 0
  | n + 1, 1 => T n n
  | n + 1, k + 2 => T (n + 1) (k + 1) + (n + 1 - 2) * T n (n + 1 - (k + 2))
termination_by n k => (n, k)

/-- A386381(n) = T(n, n). -/
def A386381 (n : ℕ) : ℕ := T n n

/-- A402435(n), as given by its Maple function. -/
def a (n : ℕ) : ℕ :=
  if n % 2 = 1 then 1 + (Nat.digits 2 n).sum
  else if n % 16 = 0 ∨ n % 16 = 2 ∨ n % 16 = 8 ∨ n % 16 = 10 then (if n = 0 then 1 else 3)
  else if n % 16 = 4 ∨ n % 16 = 12 then 2
  else if n % 16 = 6 then 0
  else 1

theorem main : ∀ n : ℕ, 1 ≤ n → (a n : ℤ) = n + 1 - padicValNat 2 (A386381 n) := by
  sorry

end OMA.S_oeis_a402435
