import Mathlib
/-! # Numerical scheme for the sphere
Source: https://mathoverflow.net/questions/255273

The proposed Hessian error estimate has no finite constant, even with a
non-strict inequality. We model surface area as a measure on ambient space
supported on the unit sphere, with its usual total mass 4π. In fact only
that mass is needed for the obstruction. The sum enumerates precisely the
integer triples of squared length 5, rescaled to the unit sphere.
-/
namespace OMA.S_mo_255273
open MeasureTheory
abbrev E := EuclideanSpace ℝ (Fin 3)
def nodes : Finset (Fin 3 → Fin 5) :=
  Finset.univ.filter (fun v => (∑ i : Fin 3, (((v i).val : ℤ) - 2)^2) = 5)
noncomputable def point (v : Fin 3 → Fin 5) : E :=
  WithLp.toLp 2 (fun i => (((v i).val : ℝ) - 2) / Real.sqrt 5)
noncomputable def hessianBound (f : E → ℝ) : ℝ :=
  ⨆ ξ : {x : E // ‖x‖ = 1}, |(fderiv ℝ (fderiv ℝ f) (0 : E) ξ.val) ξ.val|
theorem main :
    ∀ σ : Measure E, σ.real Set.univ = 4 * Real.pi →
    σ (Metric.sphere (0 : E) 1)ᶜ = 0 →
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → ℝ, ContDiff ℝ ⊤ f →
      |(∫ x, f x ∂σ) - ∑ v ∈ nodes, f (point v)| ≤ C * hessianBound f := by
  sorry
end OMA.S_mo_255273
