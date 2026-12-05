import Mathlib

/-!
# The closed graph theorem for Banach spaces

The question asks for conditions on `X` under which the closed graph theorem applies to linear maps
into `C(X)`, noting that it holds when `C(X)` is an F-space. Formalized here: the closed graph
theorem in its Banach-space form: a linear map between real Banach spaces with closed graph is
continuous.

Source: https://mathoverflow.net/questions/172189
-/

namespace OMA.S_mo_172189

theorem main : ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (g : E →ₗ[ℝ] F),
    IsClosed (g.graph : Set (E × F)) → Continuous g := by
  sorry

end OMA.S_mo_172189
