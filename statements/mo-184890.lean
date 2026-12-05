import Mathlib

/-!
The question asks for an orthonormal basis or a Parseval frame for Sobolev spaces. This file states
the classical fact behind the request: every real Hilbert space has a Hilbert basis, a complete
orthonormal family.

Source: https://mathoverflow.net/questions/184890
-/

namespace OMA.S_mo_184890

/-- Every real Hilbert space has a Hilbert basis. -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    ∃ (w : Set E) (b : HilbertBasis w ℝ E), ⇑b = ((↑) : w → E) := by
  sorry

end OMA.S_mo_184890
