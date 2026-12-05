import Mathlib

/-!
# OEIS A137613: Rowland's prime-generating sequence with the 1's omitted

Source: https://oeis.org/A137613
Credit: Sudharsan Rajendiran

A137613 (offset 1): omit the 1's from the first differences of Rowland's sequence
`f(n) - f(n-1) = gcd(n, f(n-1))`, `f(1) = 7`. Jon Maiga conjectured (2021) that
`a(n) = A168008(2*n+4)`, where A168008 is the sequence of first differences of the jumping divisor
sequence A168007.

Formalization conventions:
* `f` is Rowland's sequence, with `f 1 = 7` and `f n = f (n-1) + gcd(n, f (n-1))` for `n ≥ 2`
  (the value `f 0` is unused). `D k = f (k+2) - f (k+1)` (for `k ≥ 0`) is the difference sequence,
  and `a n` is its entry at the `(n-1)`-th (0-indexed) position where it is not 1, via `Nat.nth`.
* A168007 is defined on its OEIS page through a diagram of semicircles; we use the equivalent
  recurrence implemented by the PARI program on that page: `A168007(1..3) = 1, 2, 4` and, for
  `n ≥ 4`, `A168007(n) = A168007(n-1) + lpf(A168007(n-1))` if `A168007(n-1)` is odd, and
  `A168007(n-1) - 1` otherwise (lpf = least prime factor, `Nat.minFac`).
* `A168008(m) = A168007(m+1) - A168007(m)` (offset 1), computed in `ℤ`.
-/

namespace OMA.S_oeis_a137613

/-- Rowland's sequence: `f 1 = 7`, `f n = f (n-1) + gcd(n, f (n-1))` for `n ≥ 2`
(`f 0` is an unused placeholder). -/
def f : ℕ → ℕ
  | 0 => 7
  | 1 => 7
  | n + 2 => f (n + 1) + Nat.gcd (n + 2) (f (n + 1))

/-- The first differences `D k = f (k+2) - f (k+1)`, `k ≥ 0`. -/
def D (k : ℕ) : ℕ := f (k + 2) - f (k + 1)

/-- A137613(n), `n ≥ 1`: the `n`-th term of the difference sequence that is not 1. -/
noncomputable def a (n : ℕ) : ℕ := D (Nat.nth (fun k => D k ≠ 1) (n - 1))

/-- A168007, the jumping divisor sequence (offset 1; `jump 0` is an unused placeholder). -/
def jump : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | n + 4 => if jump (n + 3) % 2 = 1 then jump (n + 3) + Nat.minFac (jump (n + 3))
      else jump (n + 3) - 1

/-- A168008(m) = A168007(m+1) - A168007(m), `m ≥ 1`. -/
def A168008 (m : ℕ) : ℤ := (jump (m + 1) : ℤ) - jump m

theorem main : ∀ n : ℕ, 1 ≤ n → (a n : ℤ) = A168008 (2 * n + 4) := by
  sorry

end OMA.S_oeis_a137613
