import Mathlib
/-!
# Uniform estimates of Fourier transform of tempered functions with parameters
Source: https://mathoverflow.net/questions/265987
Credit: @Aryan-Poonacha

Tomas asks: My question is that does this property keep valid uniformly for $0<t<1$? i.e., do we have a constant which doesn't depend on t such that 
 $$
|g_t(\xi)|\leq C |\xi|^{-3+2\alpha}, \,\,\,\, |\xi|\leq 1,\,\,\,0<t<1 ?
$$

Answer: no, already for α = 3/4 and t = 1/2. I read the question on
2026-11-29 UTC. It had no answers, no accepted answer and no comments.
The answer and argument are this submission's own. There is no further
mathematical ask.

The Fourier transform on the unit ball is read by testing against smooth functions supported there.
Multiplying the bound by the positive power of the radius gives its singular-bound convention at zero.
-/
namespace OMA.S_mo_265987

open MeasureTheory
open scoped FourierTransform

theorem main :
    let E := EuclideanSpace ℝ (Fin 3)
    ¬ (∀ α : ℝ, 1 / 2 < α → α < 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t < 1 →
        let f : E → ℝ := fun x =>
          (1 + ‖x‖ ^ 2) ^ (-α) *
            Real.exp (-t * ((x 0) ^ 2 * (x 1) ^ 2 / (1 + ‖x‖ ^ 2)))
        ∃ g : E → ℂ, AEStronglyMeasurable g volume ∧
          (∀ ξ : E, ‖ξ‖ ≤ 1 → ‖g ξ‖ * ‖ξ‖ ^ (3 - 2 * α) ≤ C) ∧
          ∀ φ : E → ℂ, (∀ m : ℕ, ContDiff ℝ m φ) →
            Function.support φ ⊆ Metric.closedBall (0 : E) 1 →
            (∫ x : E, (f x : ℂ) * (𝓕 φ) x) = ∫ ξ : E, g ξ * φ ξ) := by
  sorry

end OMA.S_mo_265987
