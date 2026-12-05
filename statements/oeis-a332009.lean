import Mathlib

/-!
# A332009: Irregular triangle of numerators of the average value of the first letter over all derangements of {1, 2, ..., n} with k descents.

Source: https://oeis.org/A332009
Credit: @ceejcake

Conjecture (in the entry): T(n, 1) = A083329(n - 1).

Reading:
* The triangle has offset 2: row `n ≥ 2`, column `k ≥ 1` (even-indexed rows have length `n - 1`,
  odd-indexed rows have length `n - 2`). For example `T(4, 1) = 11`, since the derangements of
  four letters with one descent are `[2,3,4,1]`, `[2,4,1,3]`, `[3,4,1,2]`, `[4,1,2,3]` and the
  average of their first letters is `11/4`.
* A permutation of `{1, ..., n}` is written as the word `[w(1), ..., w(n)]`; here it is a list
  `w` that is a permutation of `[1, ..., n]` (the members of `List.permutations`).
* `w` is a derangement if it has no fixed point: the entry at (0-based) position `i` is never
  `i + 1`. A descent is a position `i` with `w(i) > w(i + 1)`.
* `average n k` is the average, as a rational number, of the first letter over all derangements
  of `{1, ..., n}` with exactly `k` descents, and `T n k` is its numerator in lowest terms
  (`Rat.num`, which is nonnegative here, taken in `ℕ`). Outside the triangle, where there is no
  such derangement, the quotient is `0 / 0 = 0` and `T n k = 0`; this does not matter here, since
  `T(n, 1)` is in the triangle for every `n ≥ 2`.
* A083329 (offset 0): `a(0) = 1` and `a(m) = 3 * 2^(m-1) - 1` for `m > 0`.
* The conjecture is stated for every row, `n ≥ 2`.
-/

namespace OMA.S_oeis_a332009

/-- The permutations of `{1, ..., n}`, written as words. -/
def perms (n : ℕ) : List (List ℕ) := (List.range' 1 n).permutations

/-- The word `w` has no fixed point: its letter at (0-based) position `i` is never `i + 1`. -/
def IsDerangement (w : List ℕ) : Prop := ∀ i (h : i < w.length), w[i] ≠ i + 1

instance (w : List ℕ) : Decidable (IsDerangement w) := by
  unfold IsDerangement
  infer_instance

/-- The number of descents of a word: positions where a letter is greater than the next one. -/
def descents : List ℕ → ℕ
  | a :: b :: w => (if b < a then 1 else 0) + descents (b :: w)
  | _ => 0

/-- The first letter of a word (`0` for the empty word, which never occurs below). -/
def firstLetter (w : List ℕ) : ℕ := w.headD 0

/-- The derangements of `{1, ..., n}` with exactly `k` descents. -/
def derangementsWithDescents (n k : ℕ) : List (List ℕ) :=
  (perms n).filter (fun w => decide (IsDerangement w) && descents w == k)

/-- The average value of the first letter over all derangements of `{1, ..., n}` with exactly
`k` descents. -/
def average (n k : ℕ) : ℚ :=
  (((derangementsWithDescents n k).map firstLetter).sum : ℚ) /
    ((derangementsWithDescents n k).length : ℚ)

/-- A332009: `T(n, k)` is the numerator of `average n k` in lowest terms. -/
def T (n k : ℕ) : ℕ := (average n k).num.natAbs

/-- A083329: `a(0) = 1`, and `a(m) = 3 * 2^(m-1) - 1` for `m > 0`. -/
def a083329 : ℕ → ℕ
  | 0 => 1
  | m + 1 => 3 * 2 ^ m - 1

/-- The conjecture of A332009: `T(n, 1) = A083329(n - 1)` for every row `n ≥ 2`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → T n 1 = a083329 (n - 1) := by
  sorry

end OMA.S_oeis_a332009
