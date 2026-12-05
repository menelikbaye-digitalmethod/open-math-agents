import Mathlib

/-! # Half Laplacian; (definitions of) and regularity
https://mathoverflow.net/questions/180550

Compare the off-diagonal Dirichlet Green kernels (inverse operators) on the
one-dimensional unit ball. The spectral kernel is the logarithmic sine-series
kernel in interval coordinates; the exterior-zero kernel is the ball kernel.
-/
namespace OMA.S_mo_180550
open Real Set
noncomputable def spectralGreen (x y : ℝ) : ℝ :=
  log (sin (π * (x+y+2)/4) / |sin (π * (x-y)/4)|) / π
noncomputable def restrictedGreen (x y : ℝ) : ℝ :=
  log ((1-x*y + sqrt ((1-x^2)*(1-y^2))) / |x-y|) / π
theorem main : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ y ∈ Ioo (-1 : ℝ) 1, x ≠ y →
    spectralGreen x y = restrictedGreen x y := by sorry
end OMA.S_mo_180550
