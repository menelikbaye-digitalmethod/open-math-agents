import Mathlib

/-!
# A386381: divisors of a(k) divide a(k + m d) (Conjecture 1)

Source: https://oeis.org/A386381
Credit: @marcusbuffett

A386381 is the main diagonal `a(n) = T(n, n)` of the triangle A386363:
`T(n, k) = T(n, k-1) + (n-2) T(n-1, n-k)` for `1 < k ≤ n`, `T(n, 1) = T(n-1, n-1)` for `n > 0`,
and `T(n, 0) = 0^n`. (Entries outside `0 ≤ k ≤ n` are auxiliary and never used by the diagonal.)

Conjecture 1 (entry comment): if `d` is a divisor of `a(k)`, then `d` is also a divisor of
`a(m d + k)` for every natural number `m`. In particular `a(k)` divides `a(m a(k) + k)`.
-/

namespace OMA.S_oeis_a386381

/-- The triangle A386363, written with `T(n+1, k+2) = T(n+1, k+1) + (n-1) T(n, n-(k+1))`. -/
def triangle : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _n + 1, 0 => 0
  | n + 1, 1 => triangle n n
  | n + 1, k + 2 => triangle (n + 1) (k + 1) + (n - 1) * triangle n (n - (k + 1))
termination_by n k => (n, k)

/-- A386381: the main diagonal. -/
def a (n : ℕ) : ℕ := triangle n n

theorem main : (∀ k m d : ℕ, 0 < d → d ∣ a k → d ∣ a (m * d + k)) ∧
    ∀ k m : ℕ, a k ∣ a (m * a k + k) := by
  sorry

end OMA.S_oeis_a386381
