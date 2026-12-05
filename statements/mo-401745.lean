import Mathlib.Analysis.Fourier.AddCircle

/-!
# Fractionalization of finite integral transforms

The question asks whether there is an obstruction to fractionalizing a
finite integral transform. A bounded fractionalization here means a
semigroup of bounded operators with the given transform at time one.
The proposed universal assertion is that every continuous-kernel integral
operator on the unit interval admits such a semigroup. The measure on the
half-open unit interval is Lebesgue measure, and the domain is complex L².
Removing its left endpoint has no effect on the operator.

Question: Asma.
Source: https://mathoverflow.net/questions/401745
Formalization: Maurizio Parton with Codex.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace OMA.S_mo_401745

abbrev UnitInterval := Ioc (0 : ℝ) (0 + 1)

noncomputable abbrev intervalMeasure : Measure UnitInterval := Measure.comap Subtype.val volume

noncomputable abbrev IntervalL2 := Lp ℂ 2 intervalMeasure

def representsKernel (K : C(ℝ × ℝ, ℂ)) (T : IntervalL2 →L[ℂ] IntervalL2) : Prop :=
  ∀ f, (T f : UnitInterval → ℂ) =ᵐ[intervalMeasure]
    fun x => ∫ y : UnitInterval, K (x.val, y.val) * f y ∂intervalMeasure

def hasFractionalSemigroup (T : IntervalL2 →L[ℂ] IntervalL2) : Prop :=
  ∃ S : ℝ≥0 → IntervalL2 →L[ℂ] IntervalL2,
    S 0 = ContinuousLinearMap.id ℂ IntervalL2 ∧ S 1 = T ∧
      ∀ s t, S (s + t) = (S s).comp (S t)

theorem main : ∀ (K : C(ℝ × ℝ, ℂ)) (T : IntervalL2 →L[ℂ] IntervalL2),
    representsKernel K T → hasFractionalSemigroup T := by
  sorry

end OMA.S_mo_401745
