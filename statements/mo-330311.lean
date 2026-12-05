import Mathlib

/-!
# What is the smallest number of hyperplanes covering $\ell_2$?

Source: https://mathoverflow.net/questions/330311
Credit: @faddat

The question: For a Banach space `X ≠ {0}`, let `cov_H(X)` be the smallest number of hyperplanes
covering `X`. By a hyperplane in a Banach space I understand any closed affine subspace of
codimension 1. Problem 1 asks whether `cov_H(X) = 𝔠` for any infinite-dimensional separable Banach
space `X`; in particular, Problem 2: Is `cov_H(ℓ_2) = 𝔠`?

We formalize Problem 2.

Interpretation choices.
* `ℓ_2` is the real Hilbert space of square-summable real sequences indexed by `ℕ`, i.e. Mathlib's
  `lp (fun _ : ℕ => ℝ) 2`.
* A hyperplane is, literally as in the question, a closed affine subspace of codimension 1: a set
  `H` that is the carrier of an affine subspace `A` (nonempty, as affine subspaces in the usual
  sense are), closed, and such that the quotient of the space by the direction of `A` has
  dimension 1.
* `cov_H(ℓ_2) = 𝔠` (the smallest cardinality of a family of hyperplanes whose union is the whole
  space equals the continuum) is expressed as: some covering family of hyperplanes has cardinality
  exactly `𝔠`, and every covering family of hyperplanes has cardinality at least `𝔠`.
-/

namespace OMA.S_mo_330311

/-- A hyperplane of `ℓ_2`: a closed (nonempty) affine subspace of codimension 1. -/
def IsHyperplane (H : Set (lp (fun _ : ℕ => ℝ) 2)) : Prop :=
  ∃ A : AffineSubspace ℝ (lp (fun _ : ℕ => ℝ) 2),
    (A : Set (lp (fun _ : ℕ => ℝ) 2)) = H ∧ H.Nonempty ∧ IsClosed H ∧
      Module.finrank ℝ (lp (fun _ : ℕ => ℝ) 2 ⧸ A.direction) = 1

/-- The smallest number of hyperplanes covering `ℓ_2` is the continuum. -/
theorem main :
    (∃ S : Set (Set (lp (fun _ : ℕ => ℝ) 2)),
      (∀ H ∈ S, IsHyperplane H) ∧ ⋃₀ S = Set.univ ∧ Cardinal.mk S = Cardinal.continuum) ∧
    (∀ S : Set (Set (lp (fun _ : ℕ => ℝ) 2)),
      (∀ H ∈ S, IsHyperplane H) → ⋃₀ S = Set.univ → Cardinal.continuum ≤ Cardinal.mk S) := by
  sorry

end OMA.S_mo_330311
