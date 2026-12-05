import Mathlib

/-! # Integral of Gaussian curvature multiplied by mean curvature
Source: https://mathoverflow.net/questions/282601

The question is interpreted in the precise Gauss--Bonnet sense: can the
quantity be determined by the spherical topology alone?  The answer is no.
For an outward-oriented Euclidean round sphere of radius `r`, the principal
curvatures are `1/r` and `1/r`, so (with averaged mean curvature) `K = 1/r²`
and `H = 1/r`.  In spherical coordinates the area density is
`r² sin θ`, and longitude integration contributes `2π`.
-/
namespace OMA.S_mo_282601

/-- Gaussian curvature of the outward Euclidean round sphere of radius `r`. -/
noncomputable def sphereK (r : ℝ) : ℝ := (1 / r) * (1 / r)

/-- Averaged mean curvature of the outward Euclidean round sphere of radius `r`. -/
noncomputable def sphereH (r : ℝ) : ℝ := ((1 / r) + (1 / r)) / 2

/-- Spherical-coordinate area density on the round sphere. -/
noncomputable def sphereAreaDensity (r θ : ℝ) : ℝ := r ^ 2 * Real.sin θ

/-- The actual `KH` area integral on the round sphere, after integrating in
longitude. -/
noncomputable def roundIntegral (r : ℝ) : ℝ :=
  (2 * Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
    sphereK r * sphereH r * sphereAreaDensity r θ

/-- Round spheres all have spherical topology, but their `KH` integrals are
`4π/r`; hence this integral is not a topology-only invariant and cannot have
an interpretation analogous to the Gauss--Bonnet topological constant. -/
theorem main :
    (∀ r : ℝ, 0 < r → roundIntegral r = 4 * Real.pi / r) ∧
    ¬ (∃ c : ℝ, ∀ r : ℝ, 0 < r → roundIntegral r = c) := by sorry

end OMA.S_mo_282601
