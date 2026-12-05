import Mathlib

namespace OMA.S_mo_93232

open scoped Matrix ENNReal ComplexOrder

/-- The spectral matrix logarithm uses `Real.log` on each eigenvalue. Zero
eigenvalues are handled by the support condition in the divergence. -/
noncomputable def matrixLog {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : Matrix (Fin n) (Fin n) ℂ :=
  (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
    Matrix.diagonal (fun i => (Real.log (hA.eigenvalues i) : ℂ)) *
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ

/-- The generalized relative entropy of two nonnegative scalars takes value
infinity when the second scalar vanishes and the first is positive. -/
noncomputable def relativeEntropy (a b : ℝ) : ℝ≥0∞ := by
  classical
  exact if b = 0 ∧ a ≠ 0 then ⊤ else
    ENNReal.ofReal (a * (Real.log a - Real.log b) - a + b)

/-- The generalized quantum relative entropy is infinite if a nonzero
eigenspace of `A` overlaps the kernel of `B`. Otherwise it is the trace formula. -/
noncomputable def quantumRelativeEntropy {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : ℝ≥0∞ := by
  classical
  let overlap := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ *
    (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  exact if ∃ i j, hA.eigenvalues i ≠ 0 ∧ hB.eigenvalues j = 0 ∧ overlap i j ≠ 0
    then ⊤ else ENNReal.ofReal (Matrix.trace (A * (matrixLog hA - matrixLog hB) - A + B)).re

/-- MathOverflow 93232 asks whether taking the expectation along any unit
vector bounds the scalar divergence by the quantum divergence. Both matrices
are positive semidefinite and their traces are arbitrary. The extended values
give the usual convention at zero. See ppyang's proof outline at
https://mathoverflow.net/a/94306. -/
theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (v : Fin n → ℂ),
    (star v ⬝ᵥ v) = 1 →
    relativeEntropy (star v ⬝ᵥ (A *ᵥ v)).re (star v ⬝ᵥ (B *ᵥ v)).re ≤
      quantumRelativeEntropy hA.isHermitian hB.isHermitian := by
  sorry

end OMA.S_mo_93232
