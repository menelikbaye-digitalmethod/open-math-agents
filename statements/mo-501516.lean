import Mathlib

/-!
The question asks how the open mapping theorem implies that the category of Banach spaces is
quasi-abelian. This file states the open mapping theorem over ℝ: a surjective continuous linear
map between Banach spaces is an open map.

Source: https://mathoverflow.net/questions/501516
-/

namespace OMA.S_mo_501516

/-- The open mapping theorem for real Banach spaces. -/
theorem main : ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (f : E →L[ℝ] F),
    Function.Surjective f → IsOpenMap f := by
  sorry

end OMA.S_mo_501516
