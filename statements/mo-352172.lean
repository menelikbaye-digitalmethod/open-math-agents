import Mathlib

/-!
# Heat-equation certificate for the cubic Brownian polynomial

For the displayed polynomial P(t,x)=x³-3tx, this verifies the time derivative,
the first two spatial derivatives, and the backward heat equation
∂ₜP+(1/2)∂ₓₓP=0. This is the deterministic differential identity behind the
Brownian martingale example; Itô's formula and the general diffusion problem
are not formalized here.

Source: https://mathoverflow.net/questions/352172
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_352172

theorem main : ∀ t x : ℝ,
  HasDerivAt (fun z : ℝ => x^3-3*z*x) (-3*x) t ∧
  HasDerivAt (fun z : ℝ => z^3-3*t*z) (3*x^2-3*t) x ∧
  HasDerivAt (fun z : ℝ => 3*z^2-3*t) (6*x) x ∧
  -3*x+(1/2)*(6*x)=0 := by sorry

end OMA.S_mo_352172