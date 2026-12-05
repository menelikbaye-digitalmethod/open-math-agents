import Mathlib

/-!
# Non-measurability of a pathwise integral

Source: https://mathoverflow.net/questions/297498
Question by S. Surace.
Credit: MattGaiser

Formalization notes: Time is the closed unit interval with restricted Lebesgue
measure. CenteredUnit expresses finite first and second moments, mean zero,
and variance one. The two processes are measurable as maps to the product
measurable space and have the same law, matching the question's definition of
version. NullMeasurable expresses Lebesgue measurability of every sample path.
The question asks that the real pathwise integral be nonmeasurable for every
such process and version. Pathwise integrability expresses that the stated
real Lebesgue integral exists; it excludes Mathlib's totalized value for a
nonintegrable path.
-/

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal ProbabilityTheory
noncomputable section

namespace OMA.S_mo_297498

abbrev Time := Set.Icc (0 : ℝ) 1

def CenteredUnit {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) (f : Ω → ℝ) : Prop :=
  Integrable f Q ∧ Integrable (fun ω => (f ω)^2) Q ∧ (∫ ω, f ω ∂Q) = 0 ∧
    (∫ ω, (f ω)^2 ∂Q) = 1

theorem main : ∀ (Ω : Type) (m : MeasurableSpace Ω) (Q : @Measure Ω m),
    @IsProbabilityMeasure Ω m Q →
    ∀ (X Y : Ω → Time → ℝ),
      @Measurable Ω (Time → ℝ) m _ X → @Measurable Ω (Time → ℝ) m _ Y →
      (∀ t, @CenteredUnit Ω m Q (fun ω => X ω t)) →
      @iIndepFun Ω Time m (fun _ => ℝ) (fun _ => inferInstance) (fun t ω => X ω t) Q →
      Measure.map X Q = Measure.map Y Q →
      (∀ ω, NullMeasurable (Y ω) (volume : Measure Time) ∧ Integrable (Y ω) (volume : Measure Time)) →
      ¬ @Measurable Ω ℝ m _ (fun ω => ∫ t, Y ω t ∂(volume : Measure Time)) := by
  sorry

end OMA.S_mo_297498
