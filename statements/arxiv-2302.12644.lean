import Mathlib

namespace OMA.S_arxiv_2302_12644

open scoped BigOperators

/-- The initial segment of the autoconvolution of a signal on `{0, …, n}`. -/
def autoconvolution {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  ∑ j : Fin (n + 1), if j ≤ i then x j * x (i - j) else 0

/-- The extended divergence is finite on these nonnegative signals. -/
def admissible {n : ℕ} (y x : Fin (n + 1) → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ i, 0 < y i → 0 < autoconvolution x i

/-- I-divergence on its finite domain, with the terms for zero data read as
`(x * x)ₖ`. -/
noncomputable def divergence {n : ℕ} (y x : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i, (y i * Real.log (y i / autoconvolution x i) - y i + autoconvolution x i)

def minimizers {n : ℕ} (y : Fin (n + 1) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {x | admissible y x ∧ ∀ z, admissible y z → divergence y x ≤ divergence y z}

/-- The uniqueness question immediately following Problem 2.1 in Finesso and
Spreij, arXiv:2302.12644. The condition on the initial datum is the one
used in Proposition 2.1 for existence. -/
theorem main : ∀ (n : ℕ) (y : Fin (n + 1) → ℝ), (∀ i, 0 ≤ y i) → 0 < y 0 →
    (minimizers y).Subsingleton := by sorry

end OMA.S_arxiv_2302_12644
