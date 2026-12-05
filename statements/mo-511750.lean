import Mathlib

/-!
# Is there a bad sequence taken from `A ⊆ ℝ`, `|A| ≥ 2`?

Source: https://mathoverflow.net/questions/511750 (user569681, 27 May 2026; CC BY-SA 4.0)
Credit: @dzako

The question (MathOverflow 511750) reads:
  Given a sequence `(a_n)_{n=1}^∞` of real numbers, we define its det-sequence to be the sequence
  `(det(A_k))_{k=1}^∞` where `A_k` is the `k × k` matrix that lists the first `k²` elements of the
  sequence `(a_n)_{n=1}^∞` from left to right starting from the top. Given a sequence of real
  numbers we take its det-sequence, and then again take its det-sequence and so on. A sequence
  that at some point lands on a sequence that appeared earlier on in the process is said to be
  good. Fix a subset `A` of `ℝ` with `|A| ≥ 2`. Is there a bad sequence such that all of its terms
  are in `A`?

What is stated: the affirmative answer, for every such `A`: every subset `A` of `ℝ` with at least
two elements contains the terms of some bad sequence.

Conventions.
* Sequences are indexed from `0`: the source's `a_n` is `a (n - 1)` here.
* The det-sequence `D a` has `k`-th term (`k ≥ 0`) the determinant of the `(k+1) × (k+1)` matrix
  `A_{k+1}` whose entry in row `i` and column `j` (`0 ≤ i, j ≤ k`) is `a (i (k+1) + j)`: the first
  `(k+1)²` terms of `a`, written row by row from the top left.
* The process is the sequence of iterates `a, D a, D (D a), …`. A sequence `a` is good when some
  iterate equals an earlier one, `D^[j] a = D^[i] a` for some `i < j`, and bad otherwise.
* `|A| ≥ 2` means that `A` contains two distinct reals.
-/

namespace OMA.S_mo_511750

/-- The det-sequence of `a`: its `k`-th term is the determinant of the `(k+1) × (k+1)` matrix
listing the first `(k+1)²` terms of `a` row by row. -/
noncomputable def detSeq (a : ℕ → ℝ) : ℕ → ℝ :=
  fun k => Matrix.det (Matrix.of fun i j : Fin (k + 1) => a ((i : ℕ) * (k + 1) + (j : ℕ)))

/-- `a` is good: iterating the det-sequence map from `a` revisits an earlier sequence. -/
def IsGood (a : ℕ → ℝ) : Prop :=
  ∃ i j : ℕ, i < j ∧ detSeq^[j] a = detSeq^[i] a

/-- **MathOverflow 511750.** Every set of reals with at least two elements contains the terms of
a bad sequence. -/
theorem main :
    ∀ A : Set ℝ, (∃ x ∈ A, ∃ y ∈ A, x ≠ y) →
      ∃ a : ℕ → ℝ, (∀ n, a n ∈ A) ∧ ¬ IsGood a := by
  sorry

end OMA.S_mo_511750
