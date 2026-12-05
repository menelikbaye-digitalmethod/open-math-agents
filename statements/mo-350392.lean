import Mathlib

/-! # Domain of fractional powers of a positive operator
Source: https://mathoverflow.net/questions/350392 -/

namespace OMA.S_mo_350392

/-- Discrete spectral characterization: in a complete orthonormal eigenbasis,
convergence in Hilbert norm of the fractional spectral expansion is equivalent
to a weighted square-summability test on the original coefficients. The second
test specializes to the eigenvalues of the unit interval Dirichlet Laplacian. -/
theorem main :
    ∀ {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
      (b : HilbertBasis ℕ 𝕜 E) (eig : ℕ → ℝ),
      (∀ n, 0 ≤ eig n) → ∀ (α : ℝ), 0 < α → α < 1 → ∀ u : E,
      (Summable (fun n : ℕ => ((eig n ^ α : ℝ) : 𝕜) •
          (inner 𝕜 (b n) u • b n)) ↔
        Summable (fun n : ℕ => eig n ^ (2 * α) * ‖inner 𝕜 (b n) u‖ ^ 2)) ∧
      ((∀ n, eig n = (Real.pi * (n + 1 : ℝ)) ^ 2) →
        (Summable (fun n : ℕ => ((eig n ^ α : ℝ) : 𝕜) •
          (inner 𝕜 (b n) u • b n)) ↔
          Summable (fun n : ℕ => (n + 1 : ℝ) ^ (4 * α) * ‖inner 𝕜 (b n) u‖ ^ 2))) := by
  sorry

end OMA.S_mo_350392
