import Mathlib

/-!
# OEIS A372283: Array read by upward antidiagonals: A(n, k) = R(A(n-1, k)), A(1, k) = 2k-1

Source: https://oeis.org/A372283

OEIS: Collatz conjecture is equal to the claim that in each column 1 will eventually appear.
-/

namespace OMA.S_oeis_a372283

/-- Remove factors of two, with fuel. -/
def oddPart : ℕ → ℕ → ℕ
  | 0, n => n
  | f + 1, n => if n % 2 = 0 then oddPart f (n / 2) else n

/-- Reduced Collatz function: the odd part of `3n+1`. -/
def R (n : ℕ) : ℕ := oddPart (3 * n + 1) (3 * n + 1)

/-- The array, for `n ≥ 1`, `k ≥ 1`. -/
def A (n k : ℕ) : ℕ := R^[n - 1] (2 * k - 1)

/-- Locate position `m` in the antidiagonals, starting at antidiagonal `d`. -/
def locate : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, m, d => (d, m)
  | f + 1, m, d => if m ≤ d then (d, m) else locate f (m - d) (d + 1)

/-- The sequence read by upward antidiagonals, offset 1. -/
def a (m : ℕ) : ℕ :=
  A ((locate m m 1).1 + 1 - (locate m m 1).2) (locate m m 1).2

/-- The Collatz map. -/
def C (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

theorem main : (∀ m : ℕ, 0 < m → ∃ j : ℕ, C^[j] m = 1) ↔
    (∀ k : ℕ, 0 < k → ∃ n : ℕ, 0 < n ∧ A n k = 1) := by
  sorry

end OMA.S_oeis_a372283
