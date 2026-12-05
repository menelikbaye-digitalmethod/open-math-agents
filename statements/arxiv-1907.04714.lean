import Mathlib

/-!
# A contractive section of a contraction is an isometry and the adjoint

Source: https://arxiv.org/abs/1907.04714, Lemma (label `isometrylemma`) (Tobias Fritz and Bas
Westerbaan, "The universal property of infinite direct sums in C*-categories and
W*-categories")

Let `a : A ⇄ B : b` be any two morphisms (of a C*-category) such that `‖a‖ ≤ 1`, `‖b‖ ≤ 1` and
`ab = 1`. Then `b` is an isometry with `a = b*`.

Conventions: stated in the C*-category of complex Hilbert spaces and bounded operators: `A`
and `B` are complex Hilbert spaces `E` and `F`, `a : E →L[ℂ] F`, `b : F →L[ℂ] E`, `ab = 1`
is `a ∘ b = id_F`, `b*` is the Hilbert-space adjoint, and "`b` is an isometry" is `b* b = 1`.
The paper states the lemma for an arbitrary C*-category; that generality is not stated here.

Credit: @yhay81

Not stated: the paper's results on infinite direct sums in C*-categories and W*-categories.
-/

namespace OMA.S_arxiv_1907_04714

theorem main : ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (a : E →L[ℂ] F) (b : F →L[ℂ] E), ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
    a.comp b = ContinuousLinearMap.id ℂ F →
    (ContinuousLinearMap.adjoint b).comp b = ContinuousLinearMap.id ℂ F ∧
      a = ContinuousLinearMap.adjoint b := by
  sorry

end OMA.S_arxiv_1907_04714
