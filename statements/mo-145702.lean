import Mathlib

/-!
# A conserved quantity in the given differential system

For each k, the three equations in the question imply that yₖ+zₖ+xₖ is
constant. We write w(t) for the common sum Σₛ sᵃzₛ(t) and prove the
conservation law for any real parameters and any such driving function.
For simplicity the differentiable solution is assumed defined on ℝ.

Source: https://mathoverflow.net/questions/145702
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_145702

theorem main : ∀ (α β : ℝ) (w y z x : ℝ → ℝ),
    (∀ t, HasDerivAt y (-(1-α)*y t*w t - α*y t*z t) t) →
    (∀ t, HasDerivAt z ((1-α)*y t*w t + (α*y t-β)*z t) t) →
    (∀ t, HasDerivAt x (β*z t) t) →
    ∀ t, y t + z t + x t = y 0 + z 0 + x 0 := by sorry

end OMA.S_mo_145702