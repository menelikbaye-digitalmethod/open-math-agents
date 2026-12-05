import Mathlib

/-!
# The displayed Minkowski-functional formula on a unit ball

The question defines the infimum over t>0 such that tx belongs to K. For a
unit ball K, every vector has admissible positive t arbitrarily close to 0;
thus that displayed infimum is 0, unlike the usual gauge convention. We
formalize this fact in any real normed vector space.

Source: https://mathoverflow.net/questions/184588
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_184588

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E], ∀ x : E, ∀ ε : ℝ,
    0 < ε → ∃ t : ℝ, 0 < t ∧ t < ε ∧ ‖t • x‖ ≤ 1 := by sorry

end OMA.S_mo_184588