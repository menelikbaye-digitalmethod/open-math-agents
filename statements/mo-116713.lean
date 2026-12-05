import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Support

/-!
# Support of an infinitely divisible measure.

Source: https://mathoverflow.net/questions/116713

The question ranges over compact real Lie groups of every finite dimension,
including disconnected groups, with their Borel measurable spaces. The
boundaryless smooth manifold has smooth multiplication and inversion. Infinite
divisibility means the existence of a probability measure root for each
positive integer under convolution. The support is the topological support,
and being a group means being the carrier of a subgroup of the ambient group.
-/

open MeasureTheory
open scoped ContDiff Manifold MeasureTheory

namespace OMA.S_mo_116713

noncomputable def convolutionPower {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] (μ : ProbabilityMeasure G) : ℕ → ProbabilityMeasure G
  | 0 => ⟨Measure.dirac 1, inferInstance⟩
  | n + 1 => ⟨(convolutionPower μ n : Measure G) ∗ₘ (μ : Measure G), inferInstance⟩

universe u

theorem main :
    ∀ (E H G : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
      [I.Boundaryless] [Group G] [TopologicalSpace G]
      [T2Space G] [SecondCountableTopology G] [CompactSpace G]
      [ChartedSpace H G] [IsManifold I ∞ G]
      [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
      (hmul : ContMDiff (I.prod I) I ∞ (fun p : G × G ↦ p.1 * p.2))
      (hinv : ContMDiff I I ∞ (fun x : G ↦ x⁻¹))
      (μ : ProbabilityMeasure G),
      (∀ n : ℕ, 0 < n → ∃ ν : ProbabilityMeasure G, convolutionPower ν n = μ) →
      1 ∈ (μ : Measure G).support →
      ∃ K : Subgroup G, (K : Set G) = (μ : Measure G).support := by sorry

end OMA.S_mo_116713
