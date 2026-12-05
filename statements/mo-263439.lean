import Mathlib
/-! # Compact multiplicative sets consist of power-bounded elements
In a normed ring, all powers of an element of a compact submonoid remain
uniformly norm-bounded. Applied to the image of a compact subgroup of GL₁(A),
this gives the desired power-boundedness in the scalar case of the question.
Source: https://mathoverflow.net/questions/263439
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_263439
theorem main : ∀ (A : Type) [NormedRing A] (S : Submonoid A),
  IsCompact (S : Set A) → ∃ C : ℝ, ∀ x ∈ S, ∀ n : ℕ, ‖x^n‖ ≤ C := by sorry
end OMA.S_mo_263439