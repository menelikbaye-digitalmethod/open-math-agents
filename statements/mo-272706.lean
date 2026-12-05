import Mathlib

/-! # Decompositions from torus actions and compactness of (sub-)level sets
https://mathoverflow.net/questions/272706

The hypotheses do not guarantee compactness. The example is the smooth affine
line over ℂ with the usual algebraic scalar action of ℂ*. The moment map is
the restriction of the projective-line moment map, with Kähler form
`g dx ∧ dy` and metric `g (dx² + dy²)`. The differential identity encodes
both `df = -ι_V ω` for the rotation generator `V = (-y,x)` and
`grad f = (x,y)`, whose flow is positive real scaling. In particular the
unique critical point is nondegenerate since the gradient has derivative
identity there.
-/
namespace OMA.S_mo_272706
open Filter Set
open scoped Topology

theorem main :
    ∃ (f g : ℂ → ℝ),
      ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ g ∧ (∀ z, 0 < g z) ∧
      (∀ z : ℂ, Tendsto (fun t : ℂ => t * z) (𝓝[≠] 0) (𝓝 0)) ∧
      {z : ℂ | ∃ w : ℂ, Tendsto (fun t : ℂ => t * z)
        (Filter.comap (fun t : ℂ => ‖t‖) atTop) (𝓝 w)} = ({0} : Set ℂ) ∧
      IsCompact ({0} : Set ℂ) ∧
      (∀ z : ℂ, HasFDerivAt f
        (g z • (z.re • Complex.reCLM + z.im • Complex.imCLM)) z) ∧
      (∀ (z : ℂ) (s : ℝ), HasDerivAt (fun u : ℝ => (Real.exp u : ℂ) * z)
        ((Real.exp s : ℂ) * z) s) ∧
      (∃ c : ℝ, ¬ IsCompact {z : ℂ | f z ≤ c}) := by
  sorry
end OMA.S_mo_272706
