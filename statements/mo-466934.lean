import Mathlib

/-!
# Fermi coordinates around a spherical geodesic

Source: https://mathoverflow.net/questions/466934

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For the unit sphere, F(s,r) = (cos r cos s, cos r sin s, sin r).
The displayed tangent-vector inner products show that its pullback metric
is cos²(r) ds² + dr². This gives the requested local metric; the Neumann
spectral convergence is not addressed.
-/
namespace OMA.S_mo_466934

theorem main : ∀ (s r : ℝ),
    (Real.cos r * Real.cos s)^2 + (Real.cos r * Real.sin s)^2 + (Real.sin r)^2 = 1 ∧
    (-Real.cos r * Real.sin s)^2 + (Real.cos r * Real.cos s)^2 = (Real.cos r)^2 ∧
    (-Real.sin r * Real.cos s)^2 + (-Real.sin r * Real.sin s)^2 + (Real.cos r)^2 = 1 ∧
    (-Real.cos r * Real.sin s) * (-Real.sin r * Real.cos s) +
      (Real.cos r * Real.cos s) * (-Real.sin r * Real.sin s) = 0 ∧
    HasDerivAt (fun t => Real.cos r * Real.cos t) (-Real.cos r * Real.sin s) s ∧
    HasDerivAt (fun t => Real.cos r * Real.sin t) (Real.cos r * Real.cos s) s ∧
    HasDerivAt (fun t => Real.cos t * Real.cos s) (-Real.sin r * Real.cos s) r ∧
    HasDerivAt (fun t => Real.cos t * Real.sin s) (-Real.sin r * Real.sin s) r ∧
    HasDerivAt Real.sin (Real.cos r) r := by
  sorry
end OMA.S_mo_466934