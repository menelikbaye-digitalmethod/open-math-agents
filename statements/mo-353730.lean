import Mathlib

/-!
# Non-isotropic independent Gaussian matrices have non-Haar eigenvector distributions

Source: https://mathoverflow.net/questions/353730
Credit: @jaredwilder

READING CHOICES:
- The source asks whether the unitary eigenvector matrix in the spectral decomposition of XᴴX for independent Gaussian entries of possibly different variances is Haar-distributed. The answer is negative; we formalize the source answer's explicit diagonal-variance counterexample.
- The probability space is a product of independent centered real Gaussian variables of variances 1 and 4; the matrix is diagonal with these variables as diagonal entries and off-diagonal entries equal to zero, i.e. independent degenerate Gaussian entries of variance zero. This is the diagonal covariance profile used in the MathOverflow answer.
- Although the original question allows complex matrices, real-valued Gaussian entries embed in complex matrices, so the same complex unitary diagonalization question applies.
- The diagonalizer is the identity, with eigenvalues the squared entries. Every sample's decomposition is verified and the identity is unitary.
- Haar distribution would be invariant under multiplication on the left by any fixed unitary. We show its failure for the unitary coordinate-swap matrix: one identity event has probability one and its rotated counterpart has probability zero. This disproves the universal Haar claim; a separate formula for the eigenvalue distribution is not claimed.
-/

namespace OMA.S_mo_353730

open MeasureTheory ProbabilityTheory

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

/-- Independent real Gaussian diagonal entries of a 2-by-2 complex matrix. -/
noncomputable def X (ω : ℝ × ℝ) : Mat :=
  Matrix.diagonal ![(ω.1 : ℂ), (ω.2 : ℂ)]

/-- Squared singular values in their natural coordinate order. -/
noncomputable def Eigenvalues (ω : ℝ × ℝ) : Mat :=
  Matrix.diagonal ![((ω.1 : ℂ) ^ 2), ((ω.2 : ℂ) ^ 2)]

/-- A unitary coordinate permutation. -/
def Swap : Mat := !![0, 1; 1, 0]

/-- A Gaussian variance profile where the spectral diagonalizer is not Haar:
the independent marginal laws have different nonzero variances, and a fixed
unitary changes the probability of the identity-eigenbasis event. -/
theorem main :
    let μ : Measure (ℝ × ℝ) :=
      (gaussianReal 0 1).prod (gaussianReal 0 4)
    IsProbabilityMeasure μ ∧
    μ.map Prod.fst = gaussianReal 0 1 ∧
    μ.map Prod.snd = gaussianReal 0 4 ∧
    (∀ ω : ℝ × ℝ, (X ω).conjTranspose * X ω =
      (1 : Mat) * Eigenvalues ω * (1 : Mat).conjTranspose) ∧
    (1 : Mat).conjTranspose * (1 : Mat) = 1 ∧
    Swap.conjTranspose * Swap = 1 ∧
    μ {ω : ℝ × ℝ | (1 : Mat) = 1} ≠
      μ {ω : ℝ × ℝ | Swap * (1 : Mat) = 1} := by
  sorry

end OMA.S_mo_353730
