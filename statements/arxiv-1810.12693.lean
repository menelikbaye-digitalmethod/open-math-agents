import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Group.Units.Opposite

namespace OMA.S_arxiv_1810_12693

/-- The inverse-transpose isomorphism of general linear groups over opposite rings,
used to distinguish the two inner forms in Section 8.1. -/
theorem main : ∀ (D : Type*) [Ring D] (m : ℕ),
    ∃ e : (Matrix (Fin m) (Fin m) Dᵐᵒᵖ)ˣ ≃* (Matrix (Fin m) (Fin m) D)ˣ,
      ∀ g, (↑(e g) : Matrix (Fin m) (Fin m) D) =
        (↑(g⁻¹) : Matrix (Fin m) (Fin m) Dᵐᵒᵖ).transpose.map MulOpposite.unop := by
  sorry

end OMA.S_arxiv_1810_12693
