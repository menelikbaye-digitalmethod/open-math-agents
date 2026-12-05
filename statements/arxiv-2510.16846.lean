import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace OMA.S_arxiv_2510_16846

/-- The Schatten p-norm is the p-norm of the singular values. -/
noncomputable def schatten {n : ℕ} (p : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  Real.rpow
    (∑ i : Fin n, Real.rpow
      (Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i))
      p)
    (1 / p)

/-- The dimension-free sharp constant in the multi-matrix Lee inequality,
as stated in Conjecture 3.1. -/
theorem main :
    ∀ (p : ℝ), 1 < p → ∀ (m : ℕ), 2 ≤ m →
      ∃ x : ℝ, 0 < x ∧ Real.rpow x p = 2 * x + ((m : ℝ) - 1) ∧
        IsLeast
          {c : ℝ | ∀ (n : ℕ), 0 < n →
            ∀ A : Fin m → Matrix (Fin n) (Fin n) ℂ,
              schatten p (∑ i, A i) ≤ c * schatten p (∑ i, CFC.abs (A i))}
          (Real.sqrt (x * (x + ((m : ℝ) - 1))) /
            Real.rpow (Real.rpow x p + ((m : ℝ) - 1)) (1 / p)) := by
  sorry

end OMA.S_arxiv_2510_16846
