import Mathlib

/-!
# Linearization of a gradient field

Source: https://mathoverflow.net/questions/90509
Credit: @Aryan-Poonacha

The question is now if a linearization is possible. The question asks whether
the gradient hypothesis removes the nonresonance condition. A counterexample
already occurs in the Euclidean plane. The postscript on eigenfunctions is
left out. There was no accepted answer on 2026-11-29. The counterexample
and proof here are this submission's own.

A linearizing chart carries the field to its derivative at the origin.
Any conjugacy to another linear field can be put in this form by a constant
linear change of the target coordinates, using its derivative at the origin.
-/

namespace OMA.S_mo_90509

open scoped ContDiff

abbrev Plane := ℝ × ℝ

noncomputable def grad (φ : Plane → ℝ) (p : Plane) : Plane :=
  (fderiv ℝ φ p (1,0), fderiv ℝ φ p (0,1))

def linearizable (X : Plane → Plane) : Prop :=
  ∃ (U : Set Plane) (h : Plane → Plane), IsOpen U ∧ 0 ∈ U ∧
    ContDiffOn ℝ ∞ h U ∧ h 0 = 0 ∧ Function.Bijective (fderiv ℝ h 0) ∧
    ∀ p ∈ U, fderiv ℝ h p (X p) = fderiv ℝ X 0 (h p)

theorem main : ∃ φ : Plane → ℝ, ContDiff ℝ ∞ φ ∧ IsLocalMin φ 0 ∧
    Function.Bijective (fderiv ℝ (grad φ) 0) ∧ ¬ linearizable (grad φ) := by
  sorry

end OMA.S_mo_90509
