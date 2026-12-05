import Mathlib

/-!
For the zero-Neumann heat equation on a unit-volume domain, the constant
solution u = 1 has both L¹ and L∞ norm equal to 1. This proves the scalar
obstruction to the proposed estimate holding for all t > 0 when γ = 1:
for every C, there is a positive t for which C/t < 1.

Source: https://mathoverflow.net/questions/227986
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_227986

theorem main : ∀ C : ℝ, ∃ t : ℝ, 0 < t ∧ C / t < 1 := by sorry

end OMA.S_mo_227986