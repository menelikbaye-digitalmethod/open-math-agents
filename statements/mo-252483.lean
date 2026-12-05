import Mathlib

/-! # Geodesic-like curves stemming from the heat kernel on a manifold
Source: https://mathoverflow.net/questions/252483

Counterexample on the unit-length flat circle ℝ/ℤ, at coincident endpoints.
We use the classical winding-number formula for its diagonal heat kernel.
Circle paths on a time interval can be described by real lifts; projection
modulo one preserves speed. In fact the obstruction holds for *any* real
velocity profile, without even imposing the endpoint condition.
-/
namespace OMA.S_mo_252483

noncomputable def circleDiagonal (t : ℝ) : ℝ :=
  (1 / Real.sqrt (4 * Real.pi * t)) * ∑' k : ℤ, Real.exp (-((k : ℝ)^2) / (4*t))

theorem main : ∀ t : ℝ, 0 < t → ∀ v : ℝ → ℝ,
    (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-(∫ s in 0..t, (v s)^2) / 4) <
      circleDiagonal t := by sorry

end OMA.S_mo_252483
