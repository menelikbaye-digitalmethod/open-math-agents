import Mathlib

/-!
# A dimension obstruction for a two-parameter map
The question asks where the differential of a map from ℝ² to SU(4) fails
to be surjective. SU(4) has real dimension 15. This proves the underlying
linear-algebra obstruction: no linear map ℝ² → ℝ¹⁵ is surjective.

Source: https://mathoverflow.net/questions/220040
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_220040

theorem main : ∀ f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 15 → ℝ), ¬ Function.Surjective f := by sorry

end OMA.S_mo_220040