import Mathlib

/-!
# Strictly convex renorming at density ℵ₁

Source: https://mathoverflow.net/questions/297921
Credit: @ihor-sokoliuk

Antonio Avilés's question appears as Question 7.7 in Garbulińska and Kubiś,
"Remarks on Gurariĭ Spaces". Density character is the least cardinality of
a dense subset. A real Banach space admits an equivalent strictly convex
norm exactly when it is linearly homeomorphic to a strictly convex real
normed space: pull the target norm back along the isomorphism, or take the
identity map into the renormed space.

The question asks for existence without additional set-theoretic
hypotheses. Manev, Sobota and Zdomskyy (https://arxiv.org/abs/2606.13294)
established a consistency result with ℵ₁ smaller than the continuum.
-/

open scoped Cardinal

namespace OMA.S_mo_297921

/-- Is there a real Banach space of density character ℵ₁ that has no
equivalent strictly convex norm? -/
theorem main : ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
    (_ : CompleteSpace X),
    IsLeast {κ : Cardinal | ∃ s : Set X, Dense s ∧ Cardinal.mk s = κ} ℵ₁ ∧
    ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [StrictConvexSpace ℝ Y],
      ¬ Nonempty (X ≃L[ℝ] Y) := by
  sorry

end OMA.S_mo_297921
