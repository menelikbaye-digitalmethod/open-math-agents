import Mathlib

/-!
# Nonnegative third-central-moment matrix for a quartic-tilted Gaussian

Source: https://mathoverflow.net/questions/351829
Credit: @matteson

The source fixes v=(1,1) and asks whether all eigenvalues of its symmetric matrix A
are nonnegative for every positive definite real 2x2 parameter Sigma. We state this
as positive semidefiniteness, rather than the stronger strict positivity suggested
by some of the numerical observations. Sigma is the Gaussian quadratic parameter;
the covariance of the normalized quartic-tilted distribution need not equal Sigma.

The density is normalized by its Lebesgue integral. The mean and A are written as
ordinary integrals of the density, exactly expressing the expectations in the source.
The linked earlier question proves the diagonal case; no diagonality is assumed here.
-/

open scoped BigOperators Matrix
open MeasureTheory

namespace OMA.S_mo_351829

abbrev Vec := Fin 2 → ℝ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def v : Vec := fun _ => 1

noncomputable def density (Sigma : Mat) (x : Vec) : ℝ :=
  Real.exp (-((x-v) ⬝ᵥ (Sigma⁻¹ *ᵥ (x-v))) - |x 0|^4 - |x 1|^4)

noncomputable def normalization (Sigma : Mat) : ℝ :=
  ∫ x : Vec, density Sigma x

noncomputable def mean (Sigma : Mat) (i : Fin 2) : ℝ :=
  (normalization Sigma)⁻¹ * ∫ x : Vec, x i * density Sigma x

noncomputable def centered (Sigma : Mat) (x : Vec) : Vec :=
  x - mean Sigma

/-- The symmetric matrix defined by minus the tilted third central moments. -/
noncomputable def thirdMomentMatrix (Sigma : Mat) : Mat := fun i j =>
  -(normalization Sigma)⁻¹ *
    ∫ x : Vec, (centered Sigma x) i *
      ((centered Sigma x) ⬝ᵥ (Sigma⁻¹ *ᵥ v)) *
      (centered Sigma x) j * density Sigma x

theorem main : ∀ (Sigma : Mat), Sigma.PosDef → (thirdMomentMatrix Sigma).PosSemidef := by
  sorry

end OMA.S_mo_351829
