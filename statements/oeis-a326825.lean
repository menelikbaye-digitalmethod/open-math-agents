import Mathlib

/-!
# OEIS A326825: iterations of k -> k/2 or k + next triangular number, to reach 1 or 5

Source: https://oeis.org/A326825
Credit: Sudharsan Rajendiran

A326825(n) is the number of iterations needed to reach 1 or 5 starting at `n` under the map
`k -> k/2` if `k` is even, otherwise `k + (smallest triangular number > k)`, with `a(n) = -1` if the
trajectory never reaches 1 or 5 (offset 1; data 0, 1, 6, 2, 0, 7, 7, 3, 5, 1, 12, ...). The entry
conjectures that the algorithm always terminates at 1 or 5 (verified by Jim Nastos for n <= 354999
and by Jon E. Schoenfield for n <= 10^9, Oct 2019), i.e. that `a(n) ≠ -1` for all `n ≥ 1`.

Conventions: `nextTri k` is the least triangular number `m (m + 1) / 2` strictly greater than `k`;
`f` is the map; the conjecture says every positive `n` has some iterate `f^[i] n` equal to 1 or 5.
-/

namespace OMA.S_oeis_a326825

/-- The smallest triangular number `m (m + 1) / 2` that is strictly greater than `k`. -/
noncomputable def nextTri (k : ℕ) : ℕ :=
  sInf {t : ℕ | k < t ∧ ∃ m : ℕ, t = m * (m + 1) / 2}

/-- The map `k -> k/2` for even `k`, and `k -> k + nextTri k` for odd `k`. -/
noncomputable def f (k : ℕ) : ℕ :=
  if k % 2 = 0 then k / 2 else k + nextTri k

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ i : ℕ, f^[i] n = 1 ∨ f^[i] n = 5 := by
  sorry

end OMA.S_oeis_a326825
