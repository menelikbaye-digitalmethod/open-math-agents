import Mathlib
/-! # Gradient curves at a finite left endpoint
https://mathoverflow.net/questions/349482

Metric-flow formulation. `F h x` is the time-h gradient flow. The semigroup law,
continuity at time zero and the spatial Lipschitz estimate (uniform for short
times, as supplied by the exp(λt) gradient-flow estimate) are the standard
properties of a semiconcave gradient flow. Translate the left endpoint to 0.
-/
namespace OMA.S_mo_349482
open Filter Topology Set
 theorem main : ∀ {X : Type*} [MetricSpace X] (F : ℝ → X → X) (a : ℝ → X) (q : X) (T : ℝ), 0 < T →
 (∀ x, Tendsto (fun h => F h x) (𝓝[>] 0) (𝓝 x)) →
 (∀ s t : ℝ, 0 < s → 0 < t → ∀ x, F (s+t) x = F t (F s x)) →
 (∃ K : NNReal, ∀ t ∈ Ioo 0 T, LipschitzWith K (F t)) →
 (∀ s t : ℝ, 0 < s → 0 < t → s+t ≤ T → a (s+t) = F t (a s)) →
 Tendsto a (𝓝[>] 0) (𝓝 q) → ∀ t ∈ Ioc 0 T, a t = F t q := by sorry
end OMA.S_mo_349482
