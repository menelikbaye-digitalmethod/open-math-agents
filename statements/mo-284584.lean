import Mathlib
/-! # Iterated integral with a irregular path
https://mathoverflow.net/questions/284584 -/
open scoped ContDiff Topology
open Set
namespace OMA.S_mo_284584
/-- Neighborhood isolation for the cube construction, and failure of the proposed
analytic extension. Balls in the product max metric on real triples are open cubes.
For the second part, the path has parameter as its first coordinate, so is regular
on the smooth portion. The tested length-one integral uses the smooth form X dY - Y dX. -/
theorem main :
 (∀ b : ℝ → ℝ × ℝ × ℝ, ContinuousOn b (Icc 0 1) → InjOn b (Icc 0 1) →
   ∀ t ∈ Icc 0 1, ∀ U : Set ℝ, IsOpen U → t ∈ U → ∃ r > 0,
     ∀ s ∈ Icc 0 1, b s ∈ Metric.ball (b t) r → s ∈ U) ∧
 (∃ x y : ℝ → ℝ, ContinuousOn (fun t => (t, x t, y t)) (Icc 0 1) ∧
   InjOn (fun t => (t, x t, y t)) (Icc 0 1) ∧
   ContDiffOn ℝ ∞ x (Ioc 0 1) ∧ ContDiffOn ℝ ∞ y (Ioc 0 1) ∧
   ¬ ∃ L : ℝ, Filter.Tendsto (fun a : ℝ => ∫ t in a..1, x t * deriv y t - y t * deriv x t)
     (nhdsWithin 0 (Ioi 0)) (nhds L)) := by sorry
end OMA.S_mo_284584
