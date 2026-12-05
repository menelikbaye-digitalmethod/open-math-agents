import Mathlib

/-!
# A200648: Length of Stolarsky representation of n.

Source: https://oeis.org/A200648
Credit: @timlantin (AI-assisted: drafted with Claude Code)

## Problem statement

The OEIS entry A200648 (Casey Mongoven, Nov 19 2011; offset 1) is the length of the Stolarsky
representation of `n`. Its comment reads:

> Conjecture: a(n) is the sum of row n-1 of A385886. To obtain it, first take maximal anti-run
> lengths of binary indices of each nonnegative integer (giving A384877), then remove all
> duplicate rows (giving A385886), and finally take the sum of each remaining row. For length
> instead of sum we appear to have A200649. - Gus Wiseman, Jul 21 2025

The Stolarsky representation is the one computed by the programs of the entry (Amiram Eldar,
Jul 07 2023), with `phi` the golden ratio:

    stol(1) = [],
    stol(n) = stol(floor(n/phi^2) + 1) ++ [0]   if n != round(round(n/phi)*phi),
    stol(n) = stol(round(n/phi)) ++ [1]         otherwise,

and `a(n) = if n == 1 then 1 else length(stol(n))`.

A385886 (Gus Wiseman, Jul 14 2025; rows numbered from 0, row 0 empty): "Irregular triangle read
by rows listing the lengths of maximal anti-runs (sequences of distinct consecutive elements
increasing by more than 1) of binary indices, duplicate rows removed." "A binary index of n is
any position of a 1 in its reversed binary expansion." "This is the triangle A384877, except all
duplicates after the first instance of each composition are removed. It lists all compositions
in order of their first appearance as a row of A384877." Its Mathematica program is
`DeleteDuplicates[Table[Length/@Split[Join@@Position[Reverse[IntegerDigits[n,2]],1],#2!=#1+1&],{n,0,100}]]`.

## Conventions

* `stol` follows the programs literally, over the reals, with `Real.goldenRatio`, `round` and the
  natural-number floor. `n / phi` is never a half-integer for `n ≥ 1` (`phi` is irrational), so the
  tie-breaking rule of `round` is irrelevant. The value `stol 0 = []` is a junk value (offset 1).
  The `decreasing_by` block only justifies the recursion (both recursive arguments are smaller
  than `n` when `n ≥ 2`).
* The binary indices of `k` are `k.bitIndices.map (· + 1)`: the 1-based positions of the 1s, in
  increasing order. `List.splitBy` with the relation `b ≠ a + 1` is Mathematica's `Split` with the
  test `#2 != #1 + 1`: it cuts the list exactly between two consecutive integers.
* Row `m` of A385886 is the row of A384877 at the `m`-th (from 0) index `k` whose row has not
  occurred at any smaller index (`Nat.nth` of that predicate).
* The statement is for `n ≥ 2`. At `n = 1` the entry sets `a(1) = 1` by convention (the
  representation `stol(1)` is empty) while row 0 of A385886 is empty, with sum 0, so the
  conjecture read literally fails there; the data of A385886 ("Row sums appear to be A200648")
  only matches from `n = 2` on.
-/

namespace OMA.S_oeis_a200648

/-- The Stolarsky representation of `n`, as in the PARI and Mathematica programs of A200648. -/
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

/-- A200648: the length of the Stolarsky representation of `n`, with `a(1) = 1`. -/
noncomputable def a (n : ℕ) : ℕ := if n = 1 then 1 else (stol n).length

/-- Row `k` of A384877: the lengths of the maximal anti-runs of the binary indices of `k`. -/
def antiRunLengths (k : ℕ) : List ℕ :=
  ((k.bitIndices.map (· + 1)).splitBy (fun x y => y != x + 1)).map List.length

/-- Row `m` of A385886 (rows numbered from 0): the `m`-th distinct row of A384877, in order of
first appearance. -/
noncomputable def row (m : ℕ) : List ℕ :=
  antiRunLengths (Nat.nth (fun k => ∀ j < k, antiRunLengths j ≠ antiRunLengths k) m)

/-- Conjecture in A200648 (Gus Wiseman, Jul 21 2025): `a(n)` is the sum of row `n - 1` of
A385886 (for `n ≥ 2`; see the header for `n = 1`). -/
theorem main : ∀ n : ℕ, 2 ≤ n → a n = (row (n - 1)).sum := by
  sorry

end OMA.S_oeis_a200648
