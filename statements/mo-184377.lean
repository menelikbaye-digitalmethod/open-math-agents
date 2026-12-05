import Mathlib

namespace OMA.S_mo_184377

/-- Source: https://mathoverflow.net/questions/184377
If W=0 and P(0)=0, the exact matrix recurrence in the question has P(k)=0
for every k, for arbitrary A, Z, and sequence H. Thus its steady-state
expectation is zero in this special case; probabilistic expectation is not
formalized, and no conclusion is claimed for nonzero W. -/
theorem main : ∀ (n : ℕ) (A Z : Matrix (Fin n) (Fin n) ℝ)
    (H P : ℕ → Matrix (Fin n) (Fin n) ℝ), P 0 = 0 →
    (∀ k, P (k+1) = A * (P k - P k * Matrix.transpose (H k) *
      (H k * P k * Matrix.transpose (H k) + Z)⁻¹ * H k * P k) * Matrix.transpose A + 0) →
    ∀ k, P k = 0 := by
  sorry

end OMA.S_mo_184377