import Mathlib

namespace OMA.S_mo_253087

/-- The unit-sphere example in the question: the great-circle family
(sin t cos θ, sin t sin θ, cos t) starts at the north pole and reconverges
at the south pole at time π. The theorem also verifies that every point
lies on the unit sphere and that each coordinate satisfies γ″=−γ; it does
not classify reconvergence on general manifolds.

Source: https://mathoverflow.net/questions/253087
Formalization: Explicit Cartesian great-circle coordinates and derivatives. -/
theorem main : ∀ θ t : ℝ,
    (Real.sin t*Real.cos θ)^2 + (Real.sin t*Real.sin θ)^2 + (Real.cos t)^2 = 1 ∧
    (Real.sin 0*Real.cos θ, Real.sin 0*Real.sin θ, Real.cos 0) = (0,0,1) ∧
    (Real.sin Real.pi*Real.cos θ, Real.sin Real.pi*Real.sin θ, Real.cos Real.pi) = (0,0,-1) ∧
    deriv (fun u => deriv (fun s => Real.sin s*Real.cos θ) u) t = -(Real.sin t*Real.cos θ) ∧
    deriv (fun u => deriv (fun s => Real.sin s*Real.sin θ) u) t = -(Real.sin t*Real.sin θ) ∧
    deriv (fun u => deriv Real.cos u) t = -Real.cos t := by
  sorry

end OMA.S_mo_253087