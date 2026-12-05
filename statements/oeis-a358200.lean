import Mathlib

/-!
# OEIS A358200: frequency ranking position of the ratio of consecutive prime gaps

Source: https://oeis.org/A358200
Credit: @trnorga

A358200 (offset 4: 4, 2, 6, 1, 2, 1, 10, 11, 12, 13, ...). Write `p n` for the `n`-th prime,
1-indexed, so `p 1 = 2`, `p 2 = 3`, ..., and let

  `r n = (p n - p (n-1)) / (p (n-1) - p (n-2))`

be the ratio of the two consecutive prime gaps ending at `p n`. The entry defines `a n` as the
position of `r n` in the list of the *previous* ratios `{r i : 2 < i < n}`, that list being sorted
by decreasing frequency first and by increasing value second (exactly the tie-break of the
MATHEMATICA code `SortBy[Tally[...], {-#[[2]] &, #[[1]] &}]`); if `r n` does not occur among
those previous ratios, then `a n = n`.

Conjecture 2 of the entry is that this sequence is unbounded. That is what `main` states.

The entry also records Conjecture 1 (`a n = n` or `a n < x * n ^ y` with `x ~ 6` and `y ~ 0.4`,
verified for the first `2 ^ 16` primes) and Conjecture 3 (the relative frequencies of the ratios
approach constants); Conjecture 1 is stated only up to unspecified constants, and neither is
formalized here: the single sharp claim above is the target.

The definitions reproduce the entry's program. `Finset.Icc 3 (n - 1)` is the index range
`2 < i < n`, `freq` is the `Tally`, and the rank counts the previously seen ratios that are
either more frequent than `r n`, or equally frequent and smaller, and adds one. Checked against
the b-file for `n = 4, ..., 103`.
-/

namespace OMA.S_oeis_a358200

noncomputable section

/-- The `n`-th prime, 1-indexed: `prime 1 = 2`, `prime 2 = 3`, ... (arbitrary value at `n = 0`). -/
def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- `r n`: the ratio of the two consecutive prime gaps ending at `prime n`. -/
def r (n : ℕ) : ℚ :=
  ((prime n : ℚ) - (prime (n - 1) : ℚ)) / ((prime (n - 1) : ℚ) - (prime (n - 2) : ℚ))

/-- The ratios occurring strictly before step `n`, that is `{r i : 2 < i < n}`. -/
def prevRatios (n : ℕ) : Finset ℚ := (Finset.Icc 3 (n - 1)).image r

/-- How often the ratio `v` occurs among `r 3, r 4, ..., r (n-1)`. -/
def freq (n : ℕ) (v : ℚ) : ℕ := ((Finset.Icc 3 (n - 1)).filter (fun i => r i = v)).card

/-- `a n`: the position of `r n` among the previous ratios, sorted by decreasing frequency and,
among equally frequent ratios, by increasing value; and `n` when `r n` is a new ratio. -/
def a (n : ℕ) : ℕ :=
  if r n ∈ prevRatios n then
    ((prevRatios n).filter
      (fun v => freq n (r n) < freq n v ∨ (freq n v = freq n (r n) ∧ v < r n))).card + 1
  else n

end

theorem main : ∀ N : ℕ, ∃ n : ℕ, 4 ≤ n ∧ N < a n := by
  sorry

end OMA.S_oeis_a358200
