import Mathlib

/-!
Title: Question regarding a lemma in Principles of Algebraic Geometry
Source: https://mathoverflow.net/questions/233720

The strict inequality in the question is not valid when the changed form is
closed (so its coboundary is zero).  The Hilbert-space calculation actually
used in the lemma is the following Pythagorean identity; it gives a
non-strict inequality, and equality for a zero coboundary.
-/
namespace OMA.S_mo_233720

theorem main : ∀ {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
    (d : E →ₗ[ℝ] F) (ψ : F) (η : E),
    inner ℝ ψ (d η) = 0 →
      (‖ψ + d η‖ ^ 2 = ‖ψ‖ ^ 2 + ‖d η‖ ^ 2 ∧
        (d η = 0 → ‖ψ + d η‖ ^ 2 = ‖ψ‖ ^ 2)) := by sorry

end OMA.S_mo_233720
