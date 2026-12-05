import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Dual space of continuous functions

Source: https://mathoverflow.net/questions/83593

For every bounded real-valued continuous function on the real line, use its unique
continuous extension to the Stone–Čech compactification. Every continuous real-linear
functional on these bounded functions is integration of the extension against a unique
finite signed Radon measure, and every such measure defines a functional. Here a finite
signed Radon measure is a difference of two finite regular Borel measures.

The embedded real line is Borel. The two set integrals in the representation are
over its image and over the Stone–Čech remainder, as in the author's follow-up.
-/

namespace OMA.S_mo_83593

open MeasureTheory Set
open scoped BoundedContinuousFunction

noncomputable section

instance : MeasurableSpace (StoneCech ℝ) := borel _
instance : BorelSpace (StoneCech ℝ) := ⟨rfl⟩

/-- The image of the real line in its Stone–Čech compactification. -/
def realImage : Set (StoneCech ℝ) := range (stoneCechUnit : ℝ → StoneCech ℝ)

/-- Extend a bounded function by first viewing it as a map into a compact interval. -/
def extend (f : ℝ →ᵇ ℝ) : C(StoneCech ℝ, ℝ) :=
  letI : CompactSpace (Metric.closedBall (0 : ℝ) ‖f‖) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let g := fun x : ℝ =>
    (⟨f x, by simpa [Metric.mem_closedBall, dist_zero_right] using f.norm_coe_le_norm x⟩ :
      Metric.closedBall (0 : ℝ) ‖f‖)
  let hg : Continuous g := f.continuous.subtype_mk _
  ⟨fun y => (stoneCechExtend hg y).val,
    continuous_subtype_val.comp (continuous_stoneCechExtend hg)⟩

/-- A signed measure given by a difference of finite regular Borel measures. -/
def IsRadon (μ : SignedMeasure (StoneCech ℝ)) : Prop :=
  ∃ ν η : Measure (StoneCech ℝ),
    ∃ (_ : IsFiniteMeasure ν) (_ : IsFiniteMeasure η),
      ν.Regular ∧ η.Regular ∧ μ = ν.toSignedMeasure - η.toSignedMeasure

/-- Integration against the measure, with the split over the line and the remainder. -/
def Represents (L : (ℝ →ᵇ ℝ) →L[ℝ] ℝ) (μ : SignedMeasure (StoneCech ℝ)) : Prop :=
  ∀ f : ℝ →ᵇ ℝ,
    L f = (∫ᵛ y, extend f y ∂<•μ) ∧
    L f = (∫ᵛ y in realImage, extend f y ∂<•μ) +
      (∫ᵛ y in realImageᶜ, extend f y ∂<•μ)

theorem main :
    Topology.IsEmbedding (stoneCechUnit : ℝ → StoneCech ℝ) ∧
    MeasurableSet realImage ∧
    (∀ f : ℝ →ᵇ ℝ, (∀ x : ℝ, extend f (stoneCechUnit x) = f x) ∧
      ∀ g : C(StoneCech ℝ, ℝ), (∀ x : ℝ, g (stoneCechUnit x) = f x) → g = extend f) ∧
    (∀ L : (ℝ →ᵇ ℝ) →L[ℝ] ℝ, ∃! μ : SignedMeasure (StoneCech ℝ),
      IsRadon μ ∧ Represents L μ) ∧
    (∀ μ : SignedMeasure (StoneCech ℝ), IsRadon μ →
      ∃! L : (ℝ →ᵇ ℝ) →L[ℝ] ℝ, Represents L μ) := by sorry

end

end OMA.S_mo_83593
