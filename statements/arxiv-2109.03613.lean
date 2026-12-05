import Mathlib

/-!
# Transport of the corrected density in compressible MHD

Boqing Dong, Jiahong Wu, and Xiaoping Zhai,
*Global small solutions to a special 2½-D compressible viscous non-resistive
MHD system*, equation (4.35).
https://arxiv.org/abs/2109.03613

For the quadratic pressure law P = Aρ², let a and b be the density and
magnetic perturbations and let φ be the effective pressure from (4.1).
The continuity equations in (1.3) give a transport equation for δ = φ - 3a
whose divergence terms have coefficients δ and φ.
-/

namespace OMA.S_arxiv_2109_03613

abbrev Plane := Fin 2 → ℝ
abbrev Spacetime := ℝ × Plane

noncomputable def materialDeriv (u : Spacetime → Plane)
    (f : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  fderiv ℝ f z (1, u z)

noncomputable def spatialDiv (u : Spacetime → Plane) (z : Spacetime) : ℝ :=
  ∑ i : Fin 2, fderiv ℝ u z (0, Pi.single i 1) i

noncomputable def effectivePressure (A : ℝ) (a b : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  A * (a z + 1) ^ 2 + (1 / 2 : ℝ) * (b z + 1) ^ 2 - 3 / 2

noncomputable def densityCorrection (A : ℝ) (a b : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  effectivePressure A a b z - 3 * a z

theorem main :
    ∀ (A : ℝ) (_hA : 0 < A) (a b : Spacetime → ℝ) (u : Spacetime → Plane) (z : Spacetime),
    DifferentiableAt ℝ a z → DifferentiableAt ℝ b z →
    materialDeriv u a z + spatialDiv u z + a z * spatialDiv u z = 0 →
    materialDeriv u b z + spatialDiv u z + b z * spatialDiv u z = 0 →
    materialDeriv u (densityCorrection A a b) z +
      densityCorrection A a b z * spatialDiv u z +
      effectivePressure A a b z * spatialDiv u z = 0 := by
  sorry

end OMA.S_arxiv_2109_03613
