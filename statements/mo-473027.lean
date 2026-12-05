import Mathlib

/-!
# An order-dependent bound for a modified Bessel ratio

Source: https://mathoverflow.net/questions/473027
Credit: @matteson

This follows the question's final Update 2, which replaces the original ranges
by ν ≥ -1/2 and x > 0 and asks for an upper bound U(ν) tending to zero as
ν → +∞. No particular formula, decay rate, monotonicity, or optimality of U
is conjectured. The constant bound 2 from Update 1 does not meet the requested
vanishing condition. Derivatives are with respect to the argument x, not ν.

Mathlib has no modified Bessel I function in the pinned version. `besselI` is
the standard real series on positive arguments, with its (x/2)^ν factor pulled
outside the sum; see NIST DLMF 10.25.2, https://dlmf.nist.gov/10.25.E2.
The gamma arguments k+ν+1 are positive throughout the range used in `main`.
All auxiliary definitions are complete; no assumptions about an unspecified
special function or about the desired bound are built into them.

The source's application is control of Newton iteration for r_ν(x)=ρ. Its
Update 1 also identifies r_ν as a solution of the Riccati equation
r' = 1 - ((2ν+1)/x)r - r².
-/

namespace OMA.S_mo_473027

open Filter Topology

/-- The modified Bessel function I_ν on the positive real axis. -/
noncomputable def besselI (ν x : ℝ) : ℝ :=
  (x / 2) ^ ν * ∑' k : ℕ,
    (x / 2) ^ (2 * k) /
      ((Nat.factorial k : ℝ) * Real.Gamma ((k : ℝ) + ν + 1))

noncomputable def ratio (ν : ℝ) (x : ℝ) : ℝ :=
  besselI (ν + 1) x / besselI ν x

/-- Minus the second argument derivative divided by the first. -/
noncomputable def newtonCurvature (ν x : ℝ) : ℝ :=
  -(deriv (deriv (ratio ν)) x) / deriv (ratio ν) x

theorem main :
    ∃ U : ℝ → ℝ,
      (∀ ν : ℝ, -(1 : ℝ) / 2 ≤ ν → ∀ x : ℝ, 0 < x →
        newtonCurvature ν x ≤ U ν) ∧
      Tendsto U atTop (𝓝 (0 : ℝ)) := by
  sorry

end OMA.S_mo_473027
