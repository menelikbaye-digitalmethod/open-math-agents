import Mathlib

/-!
# Prove that the trace of α is symmetric relative to the normal line of α at 0

Source: https://mathoverflow.net/questions/375073
Credit: @Aryan-Poonacha

Prove that the trace of α is symmetric relative to the normal line of α at 0.
Identify the oriented plane with ℂ; multiplication by i is the positive
quarter turn. The signed curvature is the real inner product of T′ with iT.
For a unit tangent u, reflection in the normal direction iu multiplies the
conjugate displacement by (iu)² = −u². All hypotheses are local to the
given open interval. The request about how to use the suggested exercises is omitted.
There was no accepted answer on 2026-11-29 UTC. The answer and proof here
are this submission's own.
-/

namespace OMA.S_mo_375073

noncomputable def signedCurvature (α : ℝ → ℂ) (s : ℝ) : ℝ :=
  (star (deriv α s) * deriv (deriv α) s).im

noncomputable def normalReflection (α : ℝ → ℂ) (z : ℂ) : ℂ :=
  α 0 - (deriv α 0)^2 * star (z - α 0)

theorem main :
    ∀ (a : ℝ), 0 < a → ∀ α : ℝ → ℂ,
      (∀ s ∈ Set.Ioo (-a) a, DifferentiableAt ℝ α s ∧ DifferentiableAt ℝ (deriv α) s) →
      (∀ s ∈ Set.Ioo (-a) a, ‖deriv α s‖ = 1) →
      (∀ s ∈ Set.Ioo (-a) a, signedCurvature α s = signedCurvature α (-s)) →
      normalReflection α '' (α '' Set.Ioo (-a) a) = α '' Set.Ioo (-a) a := by
  sorry

end OMA.S_mo_375073
