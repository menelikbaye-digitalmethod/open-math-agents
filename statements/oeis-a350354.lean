import Mathlib

/-!
# A350354: Number of up/down (or down/up) patterns of length n.

Source: https://oeis.org/A350354
Credit: @timlantin

The entry (Gus Wiseman, Jan 16 2022; offset 0) defines its terms in the comment section:

  We define a pattern to be a finite sequence covering an initial interval of positive integers.
  [...] A pattern is up/down if it is alternately strictly increasing and strictly decreasing,
  starting with an increase.

and then states

  Conjecture: Also the half the number of weakly up/down patterns of length n.

So the claim is: (number of weakly up/down patterns of length n) = 2 * a(n), where a(n) is the
number of up/down patterns of length n.

Reading.
* A sequence of length `n` is a function `w : Fin n → ℕ`, and it is a pattern when its set of
  values is `{1, ..., k}` for some `k` (`k = 0` only for the empty sequence).
* Positions are indexed from 0 here, so `starting with an increase` means that the step from
  position `i` to position `i + 1` is an increase when `i` is even and a decrease when `i` is odd:
  `w 0 < w 1 > w 2 < ...`. This matches the examples of the entry, such as `(1,2,1)`, `(1,3,2)`
  and `(2,3,1)` for n = 3.
* The entry does not define `weakly up/down`. The sibling entry A345194 (same author, same day)
  states the same conjecture and defines it: `a sequence is weakly up/down if it is alternately
  weakly increasing and weakly decreasing, starting with an increase`. That is the definition
  used here: `w 0 ≤ w 1 ≥ w 2 ≤ ...`. (Starting with a weak decrease instead gives the same
  count, by the complement `w ↦ k + 1 - w`.)
* Range of n. The claim fails for n = 0 and n = 1 as written: there is exactly one pattern of
  each of these lengths, it is both up/down and weakly up/down, and 1 is not 2 * 1. The entry's
  own formula section gives the companion identity only from n = 2 on
  (`a(n > 1) = A345194(n)/2`, where A345194 carries the same conjecture). So the conjecture is
  stated for `n ≥ 2`, the range on which it is not trivially false. The data agree from n = 2:
  2 = 2 * 1, 6 = 2 * 3, 22 = 2 * 11, 102 = 2 * 51.
-/

namespace OMA.S_oeis_a350354

/-- A pattern: a finite sequence whose set of values is an initial interval `{1, ..., k}` of the
positive integers. -/
def IsPattern {n : ℕ} (w : Fin n → ℕ) : Prop :=
  ∃ k : ℕ, ∀ v : ℕ, (∃ i : Fin n, w i = v) ↔ 1 ≤ v ∧ v ≤ k

/-- Up/down: alternately strictly increasing and strictly decreasing, starting with an increase
(`w 0 < w 1 > w 2 < ...`). -/
def IsUpDown {n : ℕ} (w : Fin n → ℕ) : Prop :=
  ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 →
    (Even (i : ℕ) → w i < w j) ∧ (Odd (i : ℕ) → w j < w i)

/-- Weakly up/down: alternately weakly increasing and weakly decreasing, starting with an
increase (`w 0 ≤ w 1 ≥ w 2 ≤ ...`). -/
def IsWeaklyUpDown {n : ℕ} (w : Fin n → ℕ) : Prop :=
  ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 →
    (Even (i : ℕ) → w i ≤ w j) ∧ (Odd (i : ℕ) → w j ≤ w i)

theorem main : ∀ n : ℕ, 2 ≤ n →
    Set.ncard {w : Fin n → ℕ | IsPattern w ∧ IsWeaklyUpDown w} =
      2 * Set.ncard {w : Fin n → ℕ | IsPattern w ∧ IsUpDown w} := by
  sorry

end OMA.S_oeis_a350354
