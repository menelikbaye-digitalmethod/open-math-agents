import Mathlib

/-!
# OEIS A326923: iterations of k -> k/2 or k + (largest triangular number < k) to reach 1 or 9

Source: https://oeis.org/A326923
Credit: Sudharsan Rajendiran

A326923(n) is the number of iterations needed to reach 1 or 9 starting at `n` and using the map
`k -> k/2` if `k` is even, otherwise `k -> k + (largest triangular number < k)` (with `a(n) = -1`
if the trajectory never reaches 1 or 9). It is conjectured in the entry that this algorithm always
terminates at 1 or 9 (verified by Jim Nastos for `n ≤ 45248000`).

Conventions: the largest triangular number below `k ≥ 1` is `j(j+1)/2` with
`j = Nat.findGreatest (fun t => t * (t + 1) / 2 < k) k` (the triangular number `0` counts, so the
map sends `1` to `1`). The conjecture is stated as: for every `n ≥ 1` some iterate of the map
starting at `n` equals `1` or `9`.
-/

namespace OMA.S_oeis_a326923

/-- The largest triangular number strictly less than `k` (for `k ≥ 1`). -/
def largestTriBelow (k : ℕ) : ℕ :=
  Nat.findGreatest (fun t => t * (t + 1) / 2 < k) k *
    (Nat.findGreatest (fun t => t * (t + 1) / 2 < k) k + 1) / 2

/-- The map `k -> k/2` for even `k`, `k -> k + (largest triangular number < k)` for odd `k`. -/
def f (k : ℕ) : ℕ :=
  if k % 2 = 0 then k / 2 else k + largestTriBelow k

/-- Conjecture: every trajectory starting at a positive integer reaches 1 or 9. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ k : ℕ, f^[k] n = 1 ∨ f^[k] n = 9 := by
  sorry

end OMA.S_oeis_a326923
