import Mathlib

/-!
# OEIS A292997: minimum sets covering 1..n by elements, pair sums and pair differences

Source: https://oeis.org/A292997
Credit: Sudharsan Rajendiran

Row `n` of A292997 is the lexicographically earliest set `S_n` of minimum size such that
`{1, 2, ..., n}` is a subset of the union of `S_n`, the sums of distinct pairs in `S_n` and the
differences of pairs in `S_n`. The entry conjectures that A225687 gives the row lengths, where
`A225687(n) = A030124(n) - n` and A030124 is the complement of the Hofstadter figure-figure
sequence A005228. Since the row length is the minimum size of such a set, we state: for every
`n ≥ 1`, that minimum size equals `A030124(n) - n`.

Conventions: the sets are finite sets of positive integers; `m` is covered by `S` if `m ∈ S`, or
`m = a + b` with `a, b ∈ S`, `a ≠ b`, or `m = a - b` with `a, b ∈ S`, `b < a`. The minimum size is
an `sInf` over the sizes of covering sets (a covering set always exists, e.g. `{1, ..., n}`).
The figure-figure pair is described by its defining properties, 0-indexed: `R 0 = 1`,
`R (i + 1) = R i + S i`, both `R` and `S` strictly increasing, and every positive integer lies in
exactly one of the ranges, while `0` lies in neither. Then `A005228(i + 1) = R i` and
`A030124(i + 1) = S i`; the statement is quantified over every such pair (there is exactly one).
-/

namespace OMA.S_oeis_a292997

/-- `S` is a set of positive integers covering `{1, ..., n}` by its elements, the sums of its
distinct pairs and the differences of its pairs. -/
def Covers (n : ℕ) (S : Finset ℕ) : Prop :=
  (∀ s ∈ S, 0 < s) ∧
    ∀ m ∈ Finset.Icc 1 n, m ∈ S ∨ (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a + b = m) ∨
      (∃ a ∈ S, ∃ b ∈ S, b < a ∧ a - b = m)

/-- The length of row `n` of A292997: the minimum size of a covering set. -/
noncomputable def rowLength (n : ℕ) : ℕ :=
  sInf {k | ∃ S : Finset ℕ, S.card = k ∧ Covers n S}

/-- `R, S` (0-indexed) are the Hofstadter figure-figure sequence A005228 and its complement
A030124. -/
def IsFigureFigure (R S : ℕ → ℕ) : Prop :=
  R 0 = 1 ∧ (∀ i, R (i + 1) = R i + S i) ∧ StrictMono R ∧ StrictMono S ∧
    (∀ i, S i ≠ 0) ∧ ∀ m, 1 ≤ m → ((∃ i, R i = m) ↔ ¬ ∃ j, S j = m)

theorem main : ∀ R S : ℕ → ℕ, IsFigureFigure R S →
    ∀ n : ℕ, 1 ≤ n → rowLength n = S (n - 1) - n := by
  sorry

end OMA.S_oeis_a292997
