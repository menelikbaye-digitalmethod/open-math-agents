import Mathlib

/-!
# OEIS A247090: Eric Rowland's generalization of A132199

Source: https://oeis.org/A247090
Credit: Sudharsan Rajendiran

For `n ≥ 1` let `b(n,1) = n` and `b(n,k) = b(n,k-1) + gcd(k, b(n,k-1))` for `k ≥ 2`; A247090 is the
rectangular array `A(n,k) = b(n,k+1) - b(n,k)` (`n, k ≥ 1`) read by upward antidiagonals (this is the
definition in the Mathematica program of the entry; row 7 is A132199). Rowland's conjecture
(paraphrased in the entry): for each `n` there exists an index `N(n) ≥ 1` such that `A(n,j)` is
either 1 or prime for all `j > N(n)`.

Conventions: `b n k` follows the OEIS indexing (`b n 1 = n`; the value `b n 0 = 0` is unused);
the subtraction in `A` is exact since `b n` is increasing from index 1 on. The claim is stated for
every row `n ≥ 1`.
-/

namespace OMA.S_oeis_a247090

/-- Rowland's sequence with start `n`: `b(n,1) = n`, `b(n,k) = b(n,k-1) + gcd(k, b(n,k-1))`. -/
def b (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => n
  | k + 2 => b n (k + 1) + Nat.gcd (k + 2) (b n (k + 1))

/-- The array A247090: `A(n,k) = b(n,k+1) - b(n,k)`. -/
def A (n k : ℕ) : ℕ := b n (k + 1) - b n k

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ N : ℕ, 1 ≤ N ∧ ∀ j : ℕ, N < j → A n j = 1 ∨ (A n j).Prime := by
  sorry

end OMA.S_oeis_a247090
