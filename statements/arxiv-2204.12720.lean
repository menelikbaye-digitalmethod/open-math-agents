import Mathlib

/-!
# The Erdos similarity conjecture

Source: https://arxiv.org/abs/2204.12720
(Large sets avoiding affine copies of infinite sequences)
Credit: @faddat

From the abstract: a conjecture of Erdos states that for any infinite set A of real
numbers, there exists a set E of real numbers of positive Lebesgue measure that does not
contain any nontrivial affine copy of A. The conjecture remains open for most
fast-decaying sequences, including the geometric sequence A = {2^(-k) : k >= 1}.

A nontrivial affine copy of A is a set x + t A = {x + t a : a in A} with x real and t a
nonzero real number. A set of positive Lebesgue measure is a Lebesgue measurable set of
positive measure; it is stated here with a Borel measurable E, which is equivalent
because every Lebesgue measurable set of positive measure contains a Borel set of the
same measure, and a subset of a set avoiding all copies also avoids them.
-/

namespace OMA.S_arxiv_2204_12720

/-- The Erdős similarity conjecture: every infinite `A ⊆ ℝ` admits a measurable set `E`
of positive Lebesgue measure containing no affine copy `x + t A` with `t ≠ 0`. -/
theorem main : ∀ A : Set ℝ, A.Infinite →
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < MeasureTheory.volume E ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ ((fun a : ℝ => x + t * a) '' A ⊆ E) := by
  sorry

end OMA.S_arxiv_2204_12720
