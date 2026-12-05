import Mathlib

/-!
# OEIS A365938: Gilbreath transform of the Euler phi function, third column halved

Source: https://oeis.org/A365938
Credit: Sudharsan Rajendiran

Form the Gilbreath transform array of the Euler phi function (A000010): row `0` is
`phi(1), phi(2), phi(3), ...` and each further row is the sequence of absolute values of the
differences of consecutive entries of the previous row. A365938 (offset 1) is the third column of
this array, divided by 2. The author of the OEIS entry conjectures that the first column is
`(1, 0)` repeated, and that the second column is all 1s.

Conventions: `G k j` is entry `j` (0-indexed) of row `k` (0-indexed), so `G 0 j = phi(j + 1)` and
`G (k + 1) j = |G k (j + 1) - G k j|`. The first column is `k ↦ G k 0`, the second `k ↦ G k 1` and
the third `k ↦ G k 2`; `a n = G (n - 1) 2 / 2` for `n ≥ 1`. The conjectures are
`G k 0 = 1` for even `k`, `G k 0 = 0` for odd `k`, and `G k 1 = 1` for all `k`.
-/

namespace OMA.S_oeis_a365938

/-- The Gilbreath transform array of the Euler phi function: entry `j` of row `k`. -/
def G : ℕ → ℕ → ℕ
  | 0, j => Nat.totient (j + 1)
  | k + 1, j => Int.natAbs ((G k (j + 1) : ℤ) - G k j)

/-- A365938(n) for `n ≥ 1`: the third column of the array, divided by 2. -/
def a (n : ℕ) : ℕ := G (n - 1) 2 / 2

theorem main : (∀ k : ℕ, G k 0 = if Even k then 1 else 0) ∧ (∀ k : ℕ, G k 1 = 1) := by
  sorry

end OMA.S_oeis_a365938
