import Mathlib

/-!
# Do compact inverse-property loops (or just compact Moufang loops) have invariant uniformities and bi-invariant Haar measure?

Source: https://mathoverflow.net/questions/409658
Credit: @jwr404

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_409658

open MeasureTheory

/-- An inverse-property (IP) loop is a magma with a two-sided identity `1` and an inversion
operation `⁻¹` satisfying the left and right inverse properties `x⁻¹ * (x * y) = y` and
`(x * y) * y⁻¹ = x`. -/
class IPLoop (L : Type*) extends MulOneClass L, Inv L where
  mul_inv_cancel_left : ∀ x y : L, x⁻¹ * (x * y) = y
  mul_inv_cancel_right : ∀ x y : L, (x * y) * y⁻¹ = x

/-- A uniformity on an IP loop `L` has a basis of left-invariant entourages if every entourage
contains an entourage `E` such that `(x, y) ∈ E → (a * x, a * y) ∈ E` for all `a, x, y : L`. -/
def HasLeftInvariantUniformity (L : Type*) [UniformSpace L] [Mul L] : Prop :=
  ∀ U ∈ uniformity L, ∃ E ∈ uniformity L,
    E ⊆ U ∧ ∀ a x y : L, (x, y) ∈ E → (a * x, a * y) ∈ E

/-- A regular Borel probability measure on a compact topological IP loop `L` is a bi-invariant
Haar measure if it is strictly positive on nonempty open sets and both left- and
right-translation invariant. -/
def IsBiInvariantHaarMeasure {L : Type*} [TopologicalSpace L] [MeasurableSpace L] [Mul L]
    (μ : Measure L) : Prop :=
  IsProbabilityMeasure μ ∧
    μ.Regular ∧
    μ.IsOpenPosMeasure ∧
    (∀ a : L, Measure.map (fun x : L => a * x) μ = μ) ∧
    (∀ a : L, Measure.map (fun x : L => x * a) μ = μ)

/-- Does every compact Hausdorff topological inverse-property loop have:
1. a unique uniformity admitting a basis of left-invariant entourages, and
2. a bi-invariant regular Borel Haar measure? -/
theorem main :
    ∀ {L : Type} [IPLoop L] [UniformSpace L] [CompactSpace L] [T2Space L]
      [ContinuousMul L] [ContinuousInv L] [MeasurableSpace L] [BorelSpace L],
      HasLeftInvariantUniformity L ∧ ∃ μ : Measure L, IsBiInvariantHaarMeasure μ := by
  sorry

end OMA.S_mo_409658
