import Mathlib

/-!
# Smallest eigenvalue of a random matrix

Source: https://mathoverflow.net/questions/479130 (Rastapopoulos, 18 September 2024)
Credit: @sobrien032

Question. Let `A ∈ ℝ^{n×n}` be positive semi-definite and `b ∈ ℝ^n`. For
`x ∼ 𝒩(0,I)`, set `B₁ = A + xxᵀ` and `B₂ = A + (x + b)(x + b)ᵀ`.
“Intuitively, it seems likely to me that the following inequality should be satisfied for all
`r ≥ 0`:
`ℙ[λ_min(B₁) ≥ r] ≤ ℙ[λ_min(B₂) ≥ r]`.”
“Does this follow from classical results, or is it an open question?”

`main` states the proposed universal inequality.

Conventions:
* `n` is a positive integer, as the smallest eigenvalue requires a nonempty spectrum.
  Real positive semidefinite matrices are symmetric, as in Mathlib's `Matrix.PosSemidef`.
* `rankOneUpdate A y` is `A + yyᵀ`. Its Hermitian proof uses symmetry of the two summands.
  `smallestEigenvalue` takes the minimum of the finite set of real Hermitian eigenvalues.
* `ProbabilityTheory.stdGaussian` on `EuclideanSpace ℝ (Fin n)` is the law of the
  centered Gaussian with identity covariance. Its coordinate function `x.ofLp` is
  used in both updates. Measure evaluation gives each probability in `ℝ≥0∞`.
* The request for classical references or the problem's status is bibliographic.
  The simulations and suggested limiting behavior in the edit are observations
  about the example supplied after the proposed inequality, which is the claim asked about.
* Rastapopoulos gave a prior disproof at https://mathoverflow.net/a/479553.
-/

namespace OMA.S_mo_479130

open Matrix MeasureTheory ProbabilityTheory

/-- Add the outer product of a real coordinate vector with itself. -/
def rankOneUpdate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A + vecMulVec y y

/-- A rank-one update by a real vector preserves symmetry. -/
abbrev updateHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (y : Fin n → ℝ) : (rankOneUpdate A y).IsHermitian :=
  hA.add (by simpa using (posSemidef_vecMulVec_self_star y).isHermitian)

/-- The least eigenvalue of a real symmetric matrix of positive dimension. -/
noncomputable def smallestEigenvalue {n : ℕ} (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) : ℝ :=
  (Finset.univ.image hB.eigenvalues).min'
    (Finset.Nonempty.image ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _)

/-- Shifting the Gaussian vector increases the upper tail of the least eigenvalue. -/
theorem main : ∀ (n : ℕ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosSemidef) (b : Fin n → ℝ) (r : ℝ), 0 ≤ r →
    stdGaussian (EuclideanSpace ℝ (Fin n))
        {x | r ≤ smallestEigenvalue hn (updateHermitian hA.isHermitian x.ofLp)} ≤
    stdGaussian (EuclideanSpace ℝ (Fin n))
        {x | r ≤ smallestEigenvalue hn (updateHermitian hA.isHermitian (x.ofLp + b))} := by
  sorry

end OMA.S_mo_479130
