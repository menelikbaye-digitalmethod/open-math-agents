import Mathlib

/-!
# OEIS A358692: Gilbreath transform of 2 followed by the even-indexed primes

Source: https://oeis.org/A358692
Credit: Sudharsan Rajendiran

For a sequence `S = (s(k))`, `k ≥ 1`, let `g(1, n) = |s(n+1) - s(n)|` and
`g(k, n) = |g(k-1, n+1) - g(k-1, n)|` for `k ≥ 2`; the Gilbreath transform of `S` is `(g(n, 1))`.
A358692 is the Gilbreath transform of the primes `p(2k)` with 2 prefixed (A031369 with 2 prefixed:
`2, 3, 7, 13, 19, ...`). Clark Kimberling (Nov 2022) lists, among the conjectured examples of
Gilbreath transforms in A358691, that it is `(1, 3, 1, 1, 1, ...)`; we state this:
`a(1) = 1`, `a(2) = 3` and `a(n) = 1` for `n ≥ 3`.

Conventions: everything is 0-indexed internally: `s 0 = 2` and `s j = p(2j) = Nat.nth Nat.Prime
(2 * j - 1)` for `j ≥ 1`, `g 0 j = s j` is the initial row, `g (k+1) j = |g k (j+1) - g k j|`,
and `A358692(n) = g n 0` for `n ≥ 1`. This reproduces the listed data.
-/

namespace OMA.S_oeis_a358692

/-- `s 0 = 2` and `s j = p(2j)` for `j ≥ 1`: the sequence `2, 3, 7, 13, 19, ...` (0-indexed). -/
noncomputable def s (j : ℕ) : ℤ := if j = 0 then 2 else (Nat.nth Nat.Prime (2 * j - 1) : ℤ)

/-- The Gilbreath array: row `0` is `s`, row `k + 1` is the absolute differences of row `k`. -/
noncomputable def g : ℕ → ℕ → ℤ
  | 0, j => s j
  | k + 1, j => |g k (j + 1) - g k j|

theorem main : g 1 0 = 1 ∧ g 2 0 = 3 ∧ (∀ n : ℕ, 3 ≤ n → g n 0 = 1) := by
  sorry

end OMA.S_oeis_a358692
