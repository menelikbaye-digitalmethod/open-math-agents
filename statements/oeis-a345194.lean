import Mathlib

/-!
# A345194: Number of alternating patterns of length n.

Source: https://oeis.org/A345194
Credit: @timlantin

The entry (Gus Wiseman, Jun 17 2021; offset 0) defines its terms in the comment section:

  We define a pattern to be a finite sequence covering an initial interval of positive integers.
  [...] A sequence is alternating if it is alternately strictly increasing and strictly
  decreasing, starting with either.

and then has the comment

  From Gus Wiseman, Jan 16 2022: Conjecture: Also the number of weakly up/down patterns of
  length n, where a sequence is weakly up/down if it is alternately weakly increasing and weakly
  decreasing, starting with an increase. For example, the a(0) = 1 through a(3) = 6 weakly
  up/down patterns are: () (1) (1,1) (1,1,1) / (2,1) (1,1,2) / (2,1,1) / (2,1,2) / (2,1,3) /
  (3,1,2)

So the claim is: for every n >= 0 (the offset of the entry; the example starts at a(0)),
a(n) = (number of weakly up/down patterns of length n), where a(n) is the number of alternating
patterns of length n.

Reading.
* A sequence of length `n` is a function `w : Fin n → ℕ`, and it is a pattern when its set of
  values is `{1, ..., k}` for some `k` (`k = 0` only for the empty sequence).
* Positions are indexed from 0 here. Up/down (`starting with an increase`) means that the step
  from position `i` to position `i + 1` is an increase when `i` is even and a decrease when `i`
  is odd: `w 0 < w 1 > w 2 < ...`. Down/up is the same with the two directions exchanged.
  Alternating (`starting with either`) means up/down or down/up; the sequences of length 0 and 1
  are alternating.
* Weakly up/down is taken from the sentence of the conjecture: alternately weakly increasing and
  weakly decreasing, starting with an increase, that is `w 0 ≤ w 1 ≥ w 2 ≤ ...`.
* The example attached to the conjecture does not follow that sentence: the sequences it lists,
  such as `(2,1)`, `(2,1,1)` and `(3,1,2)`, start with a weak DEcrease (`w 0 ≥ w 1 ≤ w 2`); the
  sequences of length 3 that start with a weak increase are `(1,1,1)`, `(1,2,1)`, `(1,2,2)`,
  `(1,3,2)`, `(2,2,1)`, `(2,3,1)`. The statement follows the sentence, which is the definition.
  The two readings have the same count for every n (the complement `w ↦ k + 1 - w` on patterns
  with k letters exchanges them), and the entries A350252 and A350138 state the conjecture for
  both directions.
* No exception at small n is needed here: for n = 0 and n = 1 both counts are 1, and for n = 2
  both are 2 (`(1,2)`, `(2,1)` against `(1,1)`, `(1,2)`).
-/

namespace OMA.S_oeis_a345194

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

theorem main : ∀ n : ℕ,
    Set.ncard {w : Fin n → ℕ | IsPattern w ∧ IsAlternating w} =
      Set.ncard {w : Fin n → ℕ | IsPattern w ∧ IsWeaklyUpDown w} := by
  sorry

end OMA.S_oeis_a345194
