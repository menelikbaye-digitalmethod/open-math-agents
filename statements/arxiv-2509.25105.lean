import Mathlib

/-!
# Skew symmetry of the periodic convection trilinear form

Aaron Brunk, Jan Giesselmann, and Tabea Tscherpel,
*A posteriori existence of strong solutions to the Navier-Stokes equations in 3D*,
Equation (13) in Section 3.2.
https://arxiv.org/abs/2509.25105

Smooth fields on the unit three-torus are represented by smooth unit-periodic
lifts to three-dimensional real space. When the first field is divergence-free,
interchanging the last two arguments of the convection form reverses its sign.
-/

namespace OMA.S_arxiv_2509_25105

open scoped ContDiff
open MeasureTheory

abbrev Space := Fin 3 → ℝ

def UnitPeriodic (f : Space → ℝ) : Prop :=
  ∀ i x, f (Function.update x i (x i + 1)) = f x

noncomputable def coordDeriv (i : Fin 3) (f : Space → ℝ) (x : Space) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

noncomputable def convection (u v w : Fin 3 → Space → ℝ) : ℝ :=
  -(∫ x in Set.Icc (0 : Space) 1, ∑ i, u i x * ∑ j, v j x * coordDeriv i (w j) x)

theorem main : ∀ (u v w : Fin 3 → Space → ℝ),
    (∀ i, ContDiff ℝ ∞ (u i)) → (∀ i, ContDiff ℝ ∞ (v i)) →
    (∀ i, ContDiff ℝ ∞ (w i)) →
    (∀ i, UnitPeriodic (u i)) → (∀ i, UnitPeriodic (v i)) →
    (∀ i, UnitPeriodic (w i)) →
    (∀ x, ∑ i, coordDeriv i (u i) x = 0) →
    convection u v w = -convection u w v := by
  sorry

end OMA.S_arxiv_2509_25105
