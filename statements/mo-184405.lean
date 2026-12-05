import Mathlib

/-! Uniform bounds for a coupled parabolic system of PDE (linear)
https://mathoverflow.net/questions/184405

A counterexample on the unit-volume one-point compact Riemannian manifold,
with time horizon 1. On this manifold H¹, L², and the dual of H¹ are all ℝ
with the absolute-value norm. The maps A and B are multiplication by a and b
on the real time profiles; these are bounded on L² and A is self-adjoint.
The functional l is multiplication by c. Smooth real time profiles give
members of W on [0,1], and the pointwise equations imply the L² equations.
The last integral in the system is exactly the integrated product derivative
required of Condition (1). -/

namespace OMA.S_mo_184405

theorem main :
    ∃ (a b c C₁ C₂ f g : ℝ),
      0 < C₁ ∧ 0 ≤ C₂ ∧
      (∀ x : ℝ, a * x ^ 2 ≥ C₁ * x ^ 2 - C₂ * x ^ 2) ∧
      ∃ (u v : ℝ → ℝ → ℝ),
        (∀ ε : ℝ, 0 < ε →
          ContDiff ℝ ⊤ (u ε) ∧ ContDiff ℝ ⊤ (v ε) ∧
          (∀ t : ℝ,
            deriv (u ε) t + a * u ε t + b * u ε t + ε * v ε t = f ∧
            deriv (v ε) t - a * v ε t + ε * u ε t = g) ∧
          u ε 0 = u ε 1 - c * u ε 1 ∧
          v ε 1 = v ε 0 - c * v ε 0 ∧
          (∫ t in (0 : ℝ)..1, deriv (fun s => u ε s * v ε s) t) = 0) ∧
        (∀ M δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
          M < (∫ t in (0 : ℝ)..1, (u ε t) ^ 2) ∧
          M < (∫ t in (0 : ℝ)..1, (v ε t) ^ 2)) := by sorry

end OMA.S_mo_184405
