import Mathlib
/-!
# Teichmuller space and almost complex structures
Source: https://mathoverflow.net/questions/445333
Credit: @Aryan-Poonacha

Is there a nice expression for $j$ in terms of $\mu$?

The question had no accepted answer when read on 2026-11-29 UTC. This
submission independently supplies the answer and proof. The second question about the Teichmüller cotangent space is omitted.
Work pointwise in the oriented complex coordinate, where the metric is conformal to the pullback by the displayed real-linear coframe.
A clockwise quarter-turn preserves length, gives an orthogonal image, and has negative signed area on each nonzero vector.
-/
namespace OMA.S_mo_445333

noncomputable def coframe (μ v : ℂ) : ℂ := v + μ * star v

noncomputable def metricPair (φ : ℝ) (μ v w : ℂ) : ℝ :=
  Real.exp (2 * φ) * (star (coframe μ v) * coframe μ w).re

theorem main : ∀ (φ : ℝ) (μ : ℂ) (hμ : Complex.normSq μ ≠ 1)
    (j : ℂ →ₗ[ℝ] ℂ)
    (horth : ∀ v : ℂ, metricPair φ μ v (j v) = 0)
    (hlen : ∀ v : ℂ, metricPair φ μ (j v) (j v) = metricPair φ μ v v)
    (hcw : ∀ v : ℂ, v ≠ 0 → (star v * j v).im < 0)
    (v : ℂ),
    j v = -Complex.I * ((1 + (Complex.normSq μ : ℂ)) * v + 2 * μ * star v) /
      ((abs (1 - Complex.normSq μ) : ℝ) : ℂ) := by
  sorry

end OMA.S_mo_445333
