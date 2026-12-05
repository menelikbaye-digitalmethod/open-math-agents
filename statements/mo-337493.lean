import Mathlib

/-!
# Smooth moving frames for a variation of plane curves

Source: https://mathoverflow.net/questions/337493

This states the question in the post about the existence and smooth dependence
of the moving frame along the variation.

Formalization notes:
* The complex plane carries its real Euclidean inner product. An arbitrary
  open parameter domain has coordinates `(s, t)`, where `s` is the curve
  parameter and `t` the variation parameter. The derivative in the first
  coordinate is the tangent, and regularity means it is nonzero.
* The point of the frame is `curve q`. The frame vectors are the forward unit
  tangent and its quarter turn, with the sign choosing the frame orientation.
* The two vectors vary smoothly in both parameters. The frame is unique on the
  parameter domain for the chosen orientation and tangent direction.
-/

open scoped ContDiff

namespace OMA.S_mo_337493

noncomputable def tangent (curve : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ :=
  fderiv ℝ curve q (1, 0)

def IsMovingFrame (orientation : ℝ) (v e₁ e₂ : ℂ) : Prop :=
  ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ inner ℝ e₁ e₂ = 0 ∧
    ‖v‖ • e₁ = v ∧ e₂ = orientation • (Complex.I * e₁)

theorem main : ∀ (U : Set (ℝ × ℝ)) (curve : ℝ × ℝ → ℂ) (orientation : ℝ),
    IsOpen U → ContDiffOn ℝ ∞ curve U →
    (∀ q ∈ U, tangent curve q ≠ 0) →
    (orientation = 1 ∨ orientation = -1) →
    ∃ e₁ e₂ : ℝ × ℝ → ℂ, ContDiffOn ℝ ∞ e₁ U ∧ ContDiffOn ℝ ∞ e₂ U ∧
      (∀ q ∈ U, IsMovingFrame orientation (tangent curve q) (e₁ q) (e₂ q)) ∧
      (∀ f₁ f₂ : ℝ × ℝ → ℂ,
        (∀ q ∈ U, IsMovingFrame orientation (tangent curve q) (f₁ q) (f₂ q)) →
        Set.EqOn f₁ e₁ U ∧ Set.EqOn f₂ e₂ U) := by
  sorry

end OMA.S_mo_337493
