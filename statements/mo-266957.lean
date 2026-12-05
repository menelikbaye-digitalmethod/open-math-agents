import Mathlib

/-!
# Expected number of diagonal crossings of a lattice path: closed form

Source: https://mathoverflow.net/questions/266957
Credit: @marcusbuffett

Question (MathOverflow 266957, 2017). For a uniformly random lattice path from `(0,0)` to
`(n,n)` with unit steps right and up, the probability of exactly `r` crossings of the diagonal
is `2 C(n-1,r) / C(n+r+1,n)`, so the expected number of crossings is
`2 · n! · (n-1)! · ∑_{r=0}^{n-3} (r+2)(r+1) / ((n+r+2)! (n-r-2)!)`.
The asker asks whether this expression has a closed form.

`main` states the closed form
`2 (2^(2n-2) + 1 - C(2n-1, n-1) - n) / C(2n, n)`, for every `n ≥ 1`.

Conventions:
* The sum over `r = 0, …, n-3` is `∑ r ∈ Finset.range (n - 2)` (empty for `n ≤ 2`).
* All quantities are computed in `ℚ`; `Nat.choose` and `Nat.factorial` are cast.
-/

namespace OMA.S_mo_266957

/-- The expected number of diagonal crossings has the closed form
`2 (4^(n-1) + 1 - C(2n-1, n-1) - n) / C(2n, n)`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    2 * (n.factorial : ℚ) * ((n - 1).factorial : ℚ) *
        ∑ r ∈ Finset.range (n - 2),
          ((r : ℚ) + 2) * ((r : ℚ) + 1) /
            (((n + r + 2).factorial : ℚ) * ((n - r - 2).factorial : ℚ)) =
      2 * ((4 : ℚ) ^ (n - 1) + 1 - ((2 * n - 1).choose (n - 1) : ℚ) - n) /
        ((2 * n).choose n : ℚ) := by
  sorry

end OMA.S_mo_266957
