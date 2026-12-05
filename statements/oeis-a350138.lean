import Mathlib

/-!
# A350138: Number of non-weakly alternating patterns of length n.

Source: https://oeis.org/A350138
Credit: @timlantin

The entry (Gus Wiseman, Dec 24 2021; offset 0) defines its terms in the comment section:

  We define a pattern to be a finite sequence covering an initial interval of positive integers.
  [...] We define a sequence to be weakly alternating if it is alternately weakly increasing and
  weakly decreasing, starting with either.

and then states

  Conjecture: The directed cases, which count non-weakly up/down or non-weakly down/up patterns,
  are both equal to the strong case: A350252.

A350252 is `Number of non-alternating patterns of length n`, where (A350252) `a sequence is
alternating if it is alternately strictly increasing and strictly decreasing, starting with
either`. So the claim has two parts, for every n >= 0 (the offset of both entries): the number of
patterns of length n that are not weakly up/down is A350252(n), and the number of patterns of
length n that are not weakly down/up is A350252(n). Both parts are stated, as a conjunction. The
sequence A350138 itself (patterns that are neither weakly up/down nor weakly down/up) is not
part of the claim.

Reading.
* A sequence of length `n` is a function `w : Fin n → ℕ`, and it is a pattern when its set of
  values is `{1, ..., k}` for some `k` (`k = 0` only for the empty sequence).
* Positions are indexed from 0 here. Up/down (`starting with an increase`) means that the step
  from position `i` to position `i + 1` is an increase when `i` is even and a decrease when `i`
  is odd: `w 0 < w 1 > w 2 < ...`. Down/up is the same with the two directions exchanged.
  Alternating (`starting with either`) means up/down or down/up; the sequences of length 0 and 1
  are alternating.
* The directed cases of `weakly alternating, starting with either` are weakly up/down, starting
  with a weak increase (`w 0 ≤ w 1 ≥ w 2 ≤ ...`), and weakly down/up, starting with a weak
  decrease (`w 0 ≥ w 1 ≤ w 2 ≥ ...`). Both are claimed, so the statement does not depend on
  which of the two is called up/down.
* A350252 is defined here directly as the count of non-alternating patterns, which is its
  definition; its data 0, 0, 1, 7, 53, 439 agree with both directed counts for n = 0, ..., 5.
* The same conjecture is stated in A350252 itself (statements/oeis-a350252.lean), from the side
  of that entry.
-/

namespace OMA.S_oeis_a350138

/-- A pattern: a finite sequence whose set of values is an initial interval `{1, ..., k}` of the
positive integers. -/
def IsPattern {n : ℕ} (w : Fin n → ℕ) : Prop :=
  ∃ k : ℕ, ∀ v : ℕ, (∃ i : Fin n, w i = v) ↔ 1 ≤ v ∧ v ≤ k

/-- Up/down: alternately strictly increasing and strictly decreasing, starting with an increase
(`w 0 < w 1 > w 2 < ...`). -/
def IsUpDown {n : ℕ} (w : Fin n → ℕ) : Prop :=
  ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 →
    (Even (i : ℕ) → w i < w j) ∧ (Odd (i : ℕ) → w j < w i)

/-- Down/up: alternately strictly decreasing and strictly increasing, starting with a decrease
(`w 0 > w 1 < w 2 > ...`). -/
def IsDownUp {n : ℕ} (w : Fin n → ℕ) : Prop :=
  ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 →
    (Even (i : ℕ) → w j < w i) ∧ (Odd (i : ℕ) → w i < w j)

/-- Alternating: alternately strictly increasing and strictly decreasing, starting with either. -/
def IsAlternating {n : ℕ} (w : Fin n → ℕ) : Prop :=
  IsUpDown w ∨ IsDownUp w

/-- Weakly up/down: alternately weakly increasing and weakly decreasing, starting with an
increase (`w 0 ≤ w 1 ≥ w 2 ≤ ...`). -/
def IsWeaklyUpDown {n : ℕ} (w : Fin n → ℕ) : Prop :=
  ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 →
    (Even (i : ℕ) → w i ≤ w j) ∧ (Odd (i : ℕ) → w j ≤ w i)

/-- Weakly down/up: alternately weakly decreasing and weakly increasing, starting with a
decrease (`w 0 ≥ w 1 ≤ w 2 ≥ ...`). -/
def IsWeaklyDownUp {n : ℕ} (w : Fin n → ℕ) : Prop :=
  ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 →
    (Even (i : ℕ) → w j ≤ w i) ∧ (Odd (i : ℕ) → w i ≤ w j)

theorem main : ∀ n : ℕ,
    Set.ncard {w : Fin n → ℕ | IsPattern w ∧ ¬ IsWeaklyUpDown w} =
        Set.ncard {w : Fin n → ℕ | IsPattern w ∧ ¬ IsAlternating w} ∧
      Set.ncard {w : Fin n → ℕ | IsPattern w ∧ ¬ IsWeaklyDownUp w} =
        Set.ncard {w : Fin n → ℕ | IsPattern w ∧ ¬ IsAlternating w} := by
  sorry

end OMA.S_oeis_a350138
