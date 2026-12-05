import Mathlib

/-! Source: https://mathoverflow.net/questions/350878 -/

namespace OMA.S_mo_350878

open scoped InnerProductSpace

/-- Strict contractivity of the product of exponentials is equivalent to
nonnegativity of the eigenvalues of the Hermitian part. -/
theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : H →L[ℂ] H),
    (∀ t : ℝ, 0 < t →
      ‖NormedSpace.exp ((-(t : ℂ)) • G) *
        NormedSpace.exp ((-(t : ℂ)) • G.adjoint)‖ < 1) ↔
    (∀ (z : ℂ) (v : H), v ≠ 0 → (G + G.adjoint) v = z • v → 0 ≤ z.re) := by sorry

end OMA.S_mo_350878
