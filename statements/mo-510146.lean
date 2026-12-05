import Mathlib
/-! # About Eguchi-Hanson metric
https://mathoverflow.net/questions/510146

The Euler angle has period 4π, its half-period is the antipodal map;
the normal polar plane has period 2π and Euclidean metric
(du² + u² dψ²)/4. The quadratic invariants identify exactly the sign orbits,
including the origin. -/
namespace OMA.S_mo_510146
open Real
noncomputable def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)
noncomputable def euler (θ φ ψ : ℝ) : ℂ × ℂ :=
  (Real.cos (θ/2) * phase ((ψ+φ)/2), Real.sin (θ/2) * phase ((ψ-φ)/2))
noncomputable def invMap (p : ℂ × ℂ) := (p.1^2, p.1*p.2, p.2^2)

theorem main : (∀ θ φ ψ t : ℝ,
    (euler θ φ (ψ+t) = euler θ φ ψ ↔ ∃ k : ℤ, t = k*(4*π)) ∧
    euler θ φ (ψ+2*π) = -(euler θ φ ψ)) ∧
  (∀ u ψ t : ℝ, 0 < u → ((u/2 : ℝ) * phase (ψ+t) = (u/2 : ℝ) * phase ψ ↔ ∃ k : ℤ, t = k*(2*π))) ∧
  (∀ u ψ du dψ : ℝ,
    (du*cos ψ/2-u*sin ψ*dψ/2)^2 + (du*sin ψ/2+u*cos ψ*dψ/2)^2 = (du^2+u^2*dψ^2)/4) ∧
  (∀ p q : ℂ × ℂ, invMap p = invMap q ↔ p=q ∨ p= -q) := by sorry
end OMA.S_mo_510146
