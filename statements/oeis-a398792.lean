import Mathlib

/-!
# A398792: consecutive integers whose Collatz iterates agree, together with their parity counts

Source: https://oeis.org/A398792
Credit: @trnorga

`a(n)` counts the `r` with `0 <= r < 2 ^ n` such that the `n`-fold iterate of the Collatz map `f`
(OEIS A014682: `f x = x / 2` for even `x`, `f x = (3 * x + 1) / 2` for odd `x`) agrees on `r` and
on `r + 1`, and such that the two trajectories contain the same number of odd terms among their
first `n` iterates `r, f r, ..., f ^ (n - 1) r`.

The entry asserts `a(n + 1) >= 2 * a(n)` for all `n`, i.e. that `a(n) / 2 ^ n` is nondecreasing;
that inequality is the claim formalised in `main`. The entry sketches the argument: by Terras's
theorem the first `n` parities of a trajectory depend only on the residue modulo `2 ^ n`, whence
both `r` and `r + 2 ^ n` inherit the property counted for `r`. Terras's theorem is not available
in Mathlib, so the inequality is stated as the entry's claim. The index `n = 0` is included and is
vacuous, because `a(0) = 0` and `a(1) = 0`.

This definition was checked against the entry: it reproduces the terms
`a(1), ..., a(20) = 0, 0, 1, 3, 8, 18, 39, 82, 170, 351, 721, 1476, 3012, 6130, 12450, 25241,
51105, 103358, 208840, 421643` and the entry's exact value `a(32) / 2 ^ 32 = 0.435658...`.
-/

namespace OMA.S_oeis_a398792

/-- The Collatz map of OEIS A014682: `x / 2` for even `x`, `(3 * x + 1) / 2` for odd `x`. -/
def collatz (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- The number of odd terms among the first `n` iterates `r, f r, ..., f ^ (n - 1) r`. -/
def oddCount (n r : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i => ((collatz^[i]) r) % 2 = 1)).card

/-- `a(n)`: the number of `r < 2 ^ n` such that `f ^ n r = f ^ n (r + 1)` and both trajectories
have the same number of odd terms among their first `n` iterates. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (2 ^ n)).filter (fun r =>
    (collatz^[n]) r = (collatz^[n]) (r + 1) ∧ oddCount n r = oddCount n (r + 1))).card

/-- OEIS A398792: `2 * a(n) <= a(n + 1)` for every `n`. -/
theorem main : ∀ n : ℕ, 2 * a n ≤ a (n + 1) := by
  sorry

end OMA.S_oeis_a398792
