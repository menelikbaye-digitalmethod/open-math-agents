import Mathlib

/-!
# Rate of convergence of a test statistic towards a Gaussian random variable

Source: https://mathoverflow.net/questions/296987
Credit: @zarnab222-dev

The source computes the density of f^(-1)(X) as
rho(z) = (e^2/2) (2 + 3 log z + 2 (log z)^2) / (z^3 (log z)^3) for z >= e (and 0 below e),
and states: From this we readily get the moments: E[f^(-1)(X)] = (3/2) e and
E[(f^(-1)(X))^2] = infinity. This states both claims for that density: the integral of
z rho(z) over (e, infinity) equals (3/2) e, and z^2 rho(z) is not integrable on (e, infinity)
(for a nonnegative integrand this is the meaning of an infinite second moment). Here e is
Real.exp 1 and log is the natural logarithm.
-/

namespace OMA.S_mo_296987

/-- The density of `f⁻¹(X)` on `z ≥ e`, as written in the source. -/
noncomputable def ρ (z : ℝ) : ℝ :=
  Real.exp 1 ^ 2 / 2 * ((2 + 3 * Real.log z + 2 * Real.log z ^ 2) / (z ^ 3 * Real.log z ^ 3))

theorem main :
    (∫ z in Set.Ioi (Real.exp 1), z * ρ z) = 3 / 2 * Real.exp 1 ∧
      ¬ MeasureTheory.IntegrableOn (fun z => z ^ 2 * ρ z) (Set.Ioi (Real.exp 1)) := by
  sorry

end OMA.S_mo_296987
