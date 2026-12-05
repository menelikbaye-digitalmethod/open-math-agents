import Mathlib
/-! # Topological implications of curvature singularities
https://mathoverflow.net/questions/384376

Use geodesic parallel coordinates: on the open half-plane the line element
`dr² + f(r)² dy²` for smooth positive `f` has Gaussian curvature `-f''/f`.
The lines of constant `y` are unit-speed geodesics, so `r = 0` is a finite
affine-parameter end. There is such a surface with curvature unbounded below
at that end although it is homeomorphic to the (nonsingular Euclidean) plane.
-/
namespace OMA.S_mo_384376

theorem main : Nonempty (((Set.Ioi (0 : ℝ)) × ℝ) ≃ₜ (ℝ × ℝ)) ∧
    ∃ f : ℝ → ℝ, ContDiffOn ℝ ⊤ f (Set.Ioi 0) ∧ (∀ r > 0, 0 < f r) ∧
      ∀ δ > (0 : ℝ), ∀ B > (0 : ℝ), ∃ r ∈ Set.Ioo 0 δ,
        -(deriv (deriv f) r) / f r < -B := by sorry
end OMA.S_mo_384376
