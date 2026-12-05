import Mathlib

/-!
# A350252: Number of non-alternating patterns of length n.

Source: https://oeis.org/A350252
Credit: @timlantin

The entry (Gus Wiseman, Jan 13 2022; offset 0) defines its terms in the comment section:

  We define a pattern to be a finite sequence covering an initial interval of positive integers.
  [...] A sequence is alternating if it is alternately strictly increasing and strictly
  decreasing, starting with either.

and then states

  Conjecture: Also the number of non-weakly up/down (or down/up) patterns of length n. For
  example:
  - The a(3) = 7 non-weakly up/down patterns: (121), (122), (123), (132), (221), (231), (321)
  - The a(3) = 7 non-weakly down/up patterns: (112), (123), (211), (212), (213), (312), (321)
  - The a(3) = 7 non-alternating patterns (see example for more): (111), (112), (122), (123),
    (211), (221), (321)

So the claim has two parts, for every n >= 0 (the offset of the entry): a(n) is the number of
patterns of length n that are not weakly up/down, and a(n) is the number of patterns of length n
that are not weakly down/up, where a(n) is the number of non-alternating patterns of length n.
Both parts are stated, as a conjunction.

Reading.
* A sequence of length `n` is a function `w : Fin n → ℕ`, and it is a pattern when its set of
  values is `{1, ..., k}` for some `k` (`k = 0` only for the empty sequence).
* Positions are indexed from 0 here. Up/down (`starting with an increase`) means that the step
  from position `i` to position `i + 1` is an increase when `i` is even and a decrease when `i`
  is odd: `w 0 < w 1 > w 2 < ...`. Down/up is the same with the two directions exchanged.
  Alternating (`starting with either`) means up/down or down/up; the sequences of length 0 and 1
  are alternating.
* The entry does not define `weakly up/down`. The entries A345194 and A350138 of the same author
  do: `alternately weakly increasing and weakly decreasing, starting with an increase` (A345194)
  and, for the undirected notion, `starting with either` (A350138). So weakly up/down is
  `w 0 ≤ w 1 ≥ w 2 ≤ ...` and weakly down/up is `w 0 ≥ w 1 ≤ w 2 ≥ ...`.
* The two example lists are labelled the other way round: the seven patterns listed as
  `non-weakly up/down` are exactly those that fail `w 0 ≥ w 1 ≤ w 2`, and the seven listed as
  `non-weakly down/up` are those that fail `w 0 ≤ w 1 ≥ w 2`. Since the conjecture claims both
  directions and both are stated here, the choice of label does not change the statement.
* No exception at small n is needed: the three counts are 0, 0, 1, 7, 53 for n = 0, ..., 4.
-/

namespace OMA.S_oeis_a350252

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
    Set.ncard {w : Fin n → ℕ | IsPattern w ∧ ¬ IsAlternating w} =
        Set.ncard {w : Fin n → ℕ | IsPattern w ∧ ¬ IsWeaklyUpDown w} ∧
      Set.ncard {w : Fin n → ℕ | IsPattern w ∧ ¬ IsAlternating w} =
        Set.ncard {w : Fin n → ℕ | IsPattern w ∧ ¬ IsWeaklyDownUp w} := by
  sorry

end OMA.S_oeis_a350252
