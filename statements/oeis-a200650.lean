import Mathlib

/-!
# A200650: Number of 0's in Stolarsky representation of n.

Source: https://oeis.org/A200650

## Problem statement

The OEIS entry A200650 (Casey Mongoven, Nov 19 2011; offset 1) is the number of 0's in the
Stolarsky representation of `n`. Its comment reads:

> Conjecture: a(n) is one less than the length of row n-1 of A385817. To obtain it, first take
> maximal run lengths of binary indices of each nonnegative integer (giving A245563), then remove
> all duplicate rows (giving A385817), and finally take the length of each remaining row and
> subtract 1. For sum instead of length we appear to have A200648. For anti-runs instead of runs
> we appear to have A341259 = A200649-1. - Gus Wiseman, Jul 21 2025

The Stolarsky representation is the one computed by the programs of the entry (Amiram Eldar,
Jul 07 2023), with `phi` the golden ratio:

    stol(1) = [],
    stol(n) = stol(floor(n/phi^2) + 1) ++ [0]   if n != round(round(n/phi)*phi),
    stol(n) = stol(round(n/phi)) ++ [1]         otherwise,

and `a(n) = Count[stol[n], 0]` for `n >= 2`, with the special value `a(1) = 1` (Mathematica:
`a[n_] := If[n == 1, 1, Count[stol[n], 0]]`; PARI: `if(n == 1, 1, #s - vecsum(s))`). A200648 is
the length of the Stolarsky representation, with the same programs and the same special value
`A200648(1) = 1`.

A385817 (Gus Wiseman, Jul 14 2025; rows numbered from 0, row 0 empty): Irregular triangle read
by rows listing the lengths of maximal runs (sequences of consecutive elements increasing by 1) of
binary indices, duplicate rows removed. A binary index of n is any position of a 1 in its reversed
binary expansion. This is the triangle A245563, except all duplicates after the first instance of
each composition are removed. Its Mathematica program is
`DeleteDuplicates[Table[Length/@Split[Join@@Position[Reverse[IntegerDigits[n,2]],1],#2==#1+1&],{n,0,100}]]`.

## What is stated

* The main conjecture: for every `n >= 2`, `a(n)` is the length of row `n - 1` of A385817 minus 1.
* The second sentence: for every `n >= 2`, A200648(n) is the sum of row `n - 1` of A385817.
* The third sentence is not stated: it concerns the other triangle A385886 (anti-runs), where it
  is the conjecture of A200649 (row lengths of A385886 versus the number of 1's) together with an
  identification with A341259, a sequence defined by a different word construction (A341258).

Both claims are stated for `n >= 2` only. At `n = 1` they are false as written, because the entry
sets `a(1) = 1` and `A200648(1) = 1` by hand (data and programs), while row 0 of A385817 is
empty, of length 0 and sum 0, so one less than its length is -1. For `n >= 2` the data agree:
`a(2) = 0`, row 1 is `[1]`; `a(4) = 1`, row 3 is `[1, 1]`; `a(9) = 2`, row 8 is `[1, 1, 1]`.

## Conventions

* `stol` follows the programs literally, over the reals, with `Real.goldenRatio`, `round` and the
  natural-number floor, exactly as in the statement of A200649 (statements/oeis-a200649.lean).
  `n / phi` is never a half-integer for `n >= 1` (`phi` is irrational), so the tie-breaking rule of
  `round` is irrelevant. The value `stol 0 = []` is a junk value (offset 1). The `decreasing_by`
  block only justifies the recursion (both recursive arguments are smaller than `n` when `n >= 2`).
* The binary indices of `k` are `k.bitIndices.map (· + 1)`: the 1-based positions of the 1s, in
  increasing order. `List.splitBy` with the relation `y == x + 1` is Mathematica's `Split` with the
  test `#2 == #1 + 1`: it groups consecutive elements exactly while each is one more than the
  previous one, so the groups are the maximal runs.
* Row `m` of A385817 is the row of A245563 at the `m`-th (from 0) index `k` whose row has not
  occurred at any smaller index (`Nat.nth` of that predicate).
* One less than the length is computed in the integers, so no truncated subtraction occurs.
-/

namespace OMA.S_oeis_a200650

/-- The Stolarsky representation of `n`, as in the PARI and Mathematica programs of A200650. -/
noncomputable def stol (n : ℕ) : List ℕ :=
  if h : n ≤ 1 then []
  else if (n : ℤ) ≠ round ((round ((n : ℝ) / Real.goldenRatio) : ℝ) * Real.goldenRatio) then
    stol (⌊(n : ℝ) / Real.goldenRatio ^ 2⌋₊ + 1) ++ [0]
  else
    stol (round ((n : ℝ) / Real.goldenRatio)).toNat ++ [1]
termination_by n
decreasing_by
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    have hsq := Real.goldenRatio_sq
    have h1 := Real.one_lt_goldenRatio
    have hlt : (n : ℝ) / Real.goldenRatio ^ 2 < ((n - 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ (by positivity), Nat.cast_sub (by omega), hsq]
      push_cast
      nlinarith
    have := (Nat.floor_lt' (by omega)).2 hlt
    omega
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    have hsq := Real.goldenRatio_sq
    have h1 := Real.one_lt_goldenRatio
    have hlt : (n : ℝ) / Real.goldenRatio + 1 / 2 < ((n : ℤ) : ℝ) := by
      have : (n : ℝ) / Real.goldenRatio < n - 1 / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      push_cast
      linarith
    have := Int.floor_lt.2 hlt
    rw [← round_eq] at this
    omega

/-- A200650: the number of 0's in the Stolarsky representation of `n` (with `a(1) = 1`). -/
noncomputable def a (n : ℕ) : ℕ := if n = 1 then 1 else (stol n).count 0

/-- A200648: the length of the Stolarsky representation of `n` (with `A200648(1) = 1`). -/
noncomputable def A200648 (n : ℕ) : ℕ := if n = 1 then 1 else (stol n).length

/-- Row `k` of A245563: the lengths of the maximal runs of the binary indices of `k`. -/
def runLengths (k : ℕ) : List ℕ :=
  ((k.bitIndices.map (· + 1)).splitBy (fun x y => y == x + 1)).map List.length

/-- Row `m` of A385817 (rows numbered from 0): the `m`-th distinct row of A245563, in order of
first appearance. -/
noncomputable def row (m : ℕ) : List ℕ :=
  runLengths (Nat.nth (fun k => ∀ j < k, runLengths j ≠ runLengths k) m)

/-- Conjecture in A200650 (Gus Wiseman, Jul 21 2025), for `n >= 2`: `a(n)` is one less than the
length of row `n - 1` of A385817, and A200648(n) is the sum of that row. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    (a n : ℤ) = ((row (n - 1)).length : ℤ) - 1 ∧ A200648 n = (row (n - 1)).sum := by
  sorry

end OMA.S_oeis_a200650
