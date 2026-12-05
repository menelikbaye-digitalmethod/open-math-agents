import Mathlib

/-!
# Uniformly continuous sections for real-valued linear maps

Every surjective continuous linear map from a real normed space to ℝ has a
continuous linear, hence uniformly continuous, right inverse. This settles
the one-dimensional target case of the question; arbitrary target Banach
spaces are not addressed.

Source: https://mathoverflow.net/questions/342501
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_342501

theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (f : E →L[ℝ] ℝ), Function.Surjective f →
  ∃ g : ℝ →L[ℝ] E, Function.RightInverse g f ∧ UniformContinuous g := by sorry

end OMA.S_mo_342501