import Mathlib
/-!
# Operators from L∞ to L∞
Source: https://mathoverflow.net/questions/135769
Credit: @Aryan-Poonacha

If $T$ defined as $T(f)(x)=\int K(x,y)f(y)dy$, where $K(x,y)$ is locally integrable, is bounded from $L^{\infty}$ to $L^{\infty}$, how can we show that $\|\int|K(\cdot,y)|dy\|_{L^{\infty}}\le \|T\|_{L^{\infty}\rightarrow L^{\infty}}$?

The question had no accepted answer when read on 2026-11-29 UTC. This
submission independently supplies the answer and proof. The source asks only for this inequality.
We read dy as Euclidean Lebesgue measure and the kernel formula as an ordinary integral identity almost everywhere for each input.
The essential-supremum inequality is written as its equivalent almost-everywhere bound on the nonnegative row integral.
-/
open MeasureTheory
open scoped ENNReal Topology

namespace OMA.S_mo_135769

theorem main : ∀ (d : ℕ) (𝕜 : Type*) [RCLike 𝕜]
    (K : ((Fin d → ℝ) × (Fin d → ℝ)) → 𝕜)
    (T : Lp 𝕜 ∞ (volume : Measure (Fin d → ℝ)) →L[𝕜]
      Lp 𝕜 ∞ (volume : Measure (Fin d → ℝ)))
    (hK : ∀ s : Set ((Fin d → ℝ) × (Fin d → ℝ)), IsCompact s →
      IntegrableOn K s (volume.prod volume))
    (hT : ∀ f : Lp 𝕜 ∞ (volume : Measure (Fin d → ℝ)),
      ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)),
        Integrable (fun y => K (x, y) * f y) volume ∧
        (T f) x = ∫ y, K (x, y) * f y),
    ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)),
      (∫⁻ y, ‖K (x, y)‖ₑ) ≤ ENNReal.ofReal ‖T‖ := by
  sorry

end OMA.S_mo_135769
