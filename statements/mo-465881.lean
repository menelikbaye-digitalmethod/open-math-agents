import Mathlib
/-! # Brownian motion reflected at a trailing barrier
https://mathoverflow.net/questions/465881

A pathwise transition rule on a window whose oscillation is less than the barrier depth.
`L` is the additive correction, so the reflected path is `X + L`. The two
conditions on L express the defining maximum by its bounds and attainment.
The rule can be iterated on a fine partition of any compact time interval,
using just the unreflected extrema in each window. -/
namespace OMA.S_mo_465881

theorem main : ∀ (X L : ℝ → ℝ) (b s t m lo hi : ℝ), Continuous X → X 0 = 0 → b < 0 → 0 ≤ s → s ≤ t →
  (∀ u, 0 ≤ u → 0 ≤ L u) →
  (∀ i n u, 0 ≤ i → i ≤ n → n ≤ u → b + (X i + L i) - X n ≤ L u) →
  (∀ u, 0 ≤ u → L u = 0 ∨ ∃ i n, 0 ≤ i ∧ i ≤ n ∧ n ≤ u ∧ L u = b + (X i + L i) - X n) →
  IsGreatest ((fun i => X i + L i) '' Set.Icc 0 s) m →
  IsLeast (X '' Set.Icc s t) lo → IsGreatest (X '' Set.Icc s t) hi → hi - lo < -b →
  L t = max (L s) (b + m - lo) ∧
  IsGreatest ((fun i => X i + L i) '' Set.Icc 0 t) (max m (hi + L s)) := by sorry
end OMA.S_mo_465881
