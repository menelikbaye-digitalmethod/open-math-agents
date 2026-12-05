import Mathlib

/-!
# A smooth domain homeomorphic to a ball but not bi-Lipschitz equivalent to it

Source: https://mathoverflow.net/questions/207466
Credit: @marcusbuffett

The question imposes no boundedness hypothesis on the domain. In dimension
one, a C¹ defining function with nonzero derivative at its zeros certifies
the half-space boundary condition.
-/

namespace OMA.S_mo_207466

theorem main :
    ∃ (U : Set ℝ) (g : ℝ → ℝ),
      ContDiff ℝ 1 g ∧ U = {x | 0 < g x} ∧ (∀ x, g x = 0 → deriv g x ≠ 0) ∧
      Nonempty (U ≃ₜ Metric.ball (0 : ℝ) 1) ∧
      ¬ ∃ (f : U → Metric.ball (0 : ℝ) 1) (K : ℝ), 0 < K ∧ Function.Surjective f ∧
        ∀ x y, dist x y ≤ K * dist (f x) (f y) ∧ dist (f x) (f y) ≤ K * dist x y := by sorry

end OMA.S_mo_207466
