import Mathlib

/-!
# Radon-Nikodym derivative as a measurable function in a product space
Source: https://mathoverflow.net/questions/72978
Credit: @jaredwilder

READING CHOICES:
- X is a Polish space, represented by PolishSpace and BorelSpace typeclasses.
- The source discussion specifies a measurable group structure. We make this
  explicit as jointly Borel-measurable multiplication and Borel inversion.
  If only separate measurability of translations was intended, this is an
  additional substantive assumption needing human source review.
- P is a Borel probability measure on X.
- The probability P_x(A)=P(xA) is the pushforward of P under
  the map y ↦ x⁻¹*y, since the preimage of A is xA.
- Left and right quasi-invariance are represented by absolute continuity
  of the corresponding translated measures with respect to P.
  Only the left assumption is needed for the stated derivative.
- The desired nonnegative joint Borel function is real-valued rather than
  extended-real-valued. ENNReal.toReal converts the joint kernel derivative,
  and the equality is asserted P-almost everywhere separately for EVERY x.
- The target is the asker's strong every-x conclusion, not the previously
  known almost-every-x derivative of the measure on the product.
-/

namespace OMA.S_mo_72978

open MeasureTheory

noncomputable def leftTranslate (G : Type*) [Group G] [MeasurableSpace G]
    (P : MeasureTheory.Measure G) (x : G) : MeasureTheory.Measure G :=
  MeasureTheory.Measure.map (fun y : G => x⁻¹ * y) P

noncomputable def rightTranslate (G : Type*) [Group G] [MeasurableSpace G]
    (P : MeasureTheory.Measure G) (x : G) : MeasureTheory.Measure G :=
  MeasureTheory.Measure.map (fun y : G => y * x⁻¹) P

/-- Can a Borel density for all group translates be selected jointly
    measurably in the translating element and evaluation point? -/
theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [PolishSpace G] [MeasurableMul₂ G] [MeasurableInv G]
      (P : MeasureTheory.Measure G) [MeasureTheory.IsProbabilityMeasure P],
      (∀ x : G, leftTranslate G P x ≪ P) →
      (∀ x : G, rightTranslate G P x ≪ P) →
      ∃ Φ : G × G → ℝ,
        (∀ p : G × G, 0 ≤ Φ p) ∧
        Measurable Φ ∧
        ∀ x : G,
          (fun y : G => Φ (x, y)) =ᵐ[P]
            (fun y : G => ((leftTranslate G P x).rnDeriv P y).toReal) := by
  sorry

end OMA.S_mo_72978
