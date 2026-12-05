import Mathlib

/-!
# Approximations of the identity on Lie groups and homogeneous spaces

Source: https://mathoverflow.net/questions/160618
Credit: @alvarezpaiva

The question asks for a reference for the following approximation-of-the-identity
result: given a compact Lie group `G` acting transitively on a compact manifold `M`,
a continuous function `f : M → ℝ`, and a sequence of smooth functions `φ_n : G → ℝ`
such that:
1. the supports are nested (`tsupport (φ (n + 1)) ⊆ tsupport (φ n)`) and intersect
   to `{1}`,
2. `∫ g, φ n g ∂μ = 1` for every `n` with respect to a Haar measure `μ` on `G`,
3. `φ n ≥ 0` for every `n` (noted as optional in the question),

the convolved functions `f_n(x) := ∫ g, f (g⁻¹ • x) * φ_n g ∂μ` form a sequence of
smooth functions converging uniformly to `f`.

What is stated: the continuity and uniform convergence of `f_n` to `f` in the
general setting of a compact Hausdorff topological group `G` with Haar measure `μ`
acting continuously on a compact Hausdorff space `M`, for continuous `f : M → ℝ`
and continuous nonnegative `φ_n : G → ℝ` satisfying (1)-(3).

Not stated: the additional smoothness conclusion for `f_n` when `G` is a Lie group
acting smoothly and transitively on a smooth manifold `M` and `φ_n` are smooth.

Conventions:
* `G` and `M` live in `Type` (universe 0).
* The support of `φ n` is the topological support `tsupport (φ n)` (the closure of
  `Function.support (φ n)`), matching the standard analytical convention in which
  supports are closed and compact sets.
-/

namespace OMA.S_mo_160618

/-- Convolution of a continuous function `f : M → ℝ` on a compact Hausdorff space `M`
with an approximate identity `φ_n : G → ℝ` on a compact Hausdorff topological group `G`
equipped with a Haar measure `μ` produces continuous functions converging uniformly
to `f`. -/
theorem main :
    ∀ (G M : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (μ : MeasureTheory.Measure G) [MeasureTheory.Measure.IsHaarMeasure μ]
      [TopologicalSpace M] [CompactSpace M] [T2Space M]
      [MulAction G M] [ContinuousSMul G M]
      (f : M → ℝ) (φ : ℕ → G → ℝ),
      Continuous f →
      (∀ n, Continuous (φ n)) →
      (∀ n g, 0 ≤ φ n g) →
      (∀ n, tsupport (φ (n + 1)) ⊆ tsupport (φ n)) →
      (⋂ n, tsupport (φ n)) = {1} →
      (∀ n, ∫ g, φ n g ∂μ = 1) →
      (∀ n, Continuous (fun x => ∫ g, f (g⁻¹ • x) * φ n g ∂μ)) ∧
        TendstoUniformly (fun n x => ∫ g, f (g⁻¹ • x) * φ n g ∂μ) f Filter.atTop := by
  sorry

end OMA.S_mo_160618
