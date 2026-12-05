import Mathlib

/-!
# Positively invariant set with respect to fractional system

Source: https://mathoverflow.net/questions/194964
Credit: @jaredwilder

READING CHOICES:
- The claim investigated is positive invariance of the full nonnegative orthant in R^4 for every nonlinear continuous vector field f, with nonnegative initial data. We do not silently impose an inward-pointing boundary condition absent from the question.
- The fractional derivative is the standard Caputo derivative: the gamma-normalized integral of the ordinary derivative for 0 < alpha < 1, and the ordinary first derivative at alpha = 1.
- The order range is 0 < alpha <= 1, as explicitly used in the source's accepted mathematical answer. Disproving the universal statement at alpha = 1 is valid.
- Nonlinearity means failure of the affine-additivity identity for some pair of states at some time; this is a concrete sufficient criterion for genuinely nonaffine dynamics.
- Solutions are continuous R-to-R^4 trajectories satisfying the given system at every nonnegative time, including the nonnegative initial state at time zero.
- Positive invariance requires all four components to remain nonnegative at every nonnegative time, not merely an individual coordinate or a bounded interval.
-/

namespace OMA.S_mo_194964
open MeasureTheory
open scoped Interval

abbrev State := Fin 4 → ℝ

/-- Caputo derivative, with the classical derivative at order one. -/
noncomputable def Caputo (α : ℝ) (x : ℝ → State) (t : ℝ) : State :=
  if α = 1 then (fun i => deriv (fun s => x s i) t)
  else (fun i => (Real.Gamma (1 - α))⁻¹ *
    ∫ s in (0 : ℝ)..t, (t - s) ^ (-α) * deriv (fun r => x r i) s)

/-- The vector field is nonlinear if it fails the affine-additivity identity somewhere. -/
def Nonlinear (f : ℝ → State → State) : Prop :=
  ∃ (t : ℝ) (u v : State), f t (u + v) + f t 0 ≠ f t u + f t v


/-- For every continuous nonlinear Caputo system of order 0 < alpha <= 1,
the nonnegative orthant is positively invariant. This is the source's unsupported
universal claim, presented for formal disproof. -/
theorem main :
    ∀ α : ℝ, 0 < α → α ≤ 1 →
      ∀ f : ℝ → State → State,
      Continuous (fun tx : ℝ × State => f tx.1 tx.2) →
      Nonlinear f →
      ∀ x : ℝ → State,
        Continuous x →
        (∀ t : ℝ, 0 ≤ t → Caputo α x t = f t (x t)) →
        (∀ i, 0 ≤ x 0 i) →
        ∀ t : ℝ, 0 ≤ t → ∀ i, 0 ≤ x t i := by
  sorry

end OMA.S_mo_194964
