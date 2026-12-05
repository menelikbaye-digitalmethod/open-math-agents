import Mathlib

open scoped InnerProductSpace

namespace OMA.S_mo_250304

/-- For two k-frames in a real inner product space, the squared Frobenius
norm of the overlap matrix is at most k. This applies pointwise to the
orthonormal matrices in the question and therefore bounds every conditional
objective by k. The maximizing subset is not identified here.

Source: https://mathoverflow.net/questions/250304
Formalization: The overlap is expressed as the sum of squared inner products. -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : ℕ) (u v : Fin k → E), Orthonormal ℝ u → Orthonormal ℝ v →
    (∑ j : Fin k, ∑ i : Fin k, ‖⟪u i, v j⟫_ℝ‖^2) ≤ k := by
  sorry

end OMA.S_mo_250304