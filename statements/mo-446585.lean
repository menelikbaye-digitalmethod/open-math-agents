import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
MO 446585: Inequality for log-likelihood ratio.
Source: https://mathoverflow.net/questions/446585/inequality-for-log-likelihood-ratio
Asked by aleph, 11 May 2023 (CC BY-SA 4.0).

This is a proposed formalization, awaiting human statement review.
It expresses the finite-real supremum regime of the question, with exactly
the source's a=max(b*(sup p-1),(sup q-1)/b). The two BddAbove assumptions
make these suprema finite real numbers. The conclusion is stated in a lossless finite-or-positive-
infinite form, because log p need not be Lebesgue integrable even for a bounded
strictly positive density. No assertion relies on the default Bochner value
of a nonintegrable function. Endpoints are irrelevant to the integral.
-/

namespace OMA.S_mo_446585
open MeasureTheory Set
open scoped ENNReal

noncomputable def unit : Measure ℝ := volume.restrict (Icc 0 1)

noncomputable def cumulative (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Icc 0 x, p t

theorem main :
    ∀ (p q : ℝ → ℝ) (b : ℝ)
    (hp : AEMeasurable p unit) (hq : AEMeasurable q unit)
    (hp0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < p x)
    (hq0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < q x)
    (hpmass : (∫ x, p x ∂unit) = 1) (hqmass : (∫ x, q x ∂unit) = 1)
    (hpbdd : BddAbove (p '' Icc (0 : ℝ) 1))
    (hqbdd : BddAbove (q '' Icc (0 : ℝ) 1))
    (hb : 0 < b) (hb1 : b ≤ 1)
    (hBp : ∀ x ∈ Ioo (0 : ℝ) 1, b ^ 2 ≤ q (cumulative p x) / p x),
    let a := max (b * (sSup (p '' Icc (0 : ℝ) 1) - 1))
      ((sSup (q '' Icc (0 : ℝ) 1) - 1) / b)
    (Integrable (fun x => Real.log (q x / p x)) unit ∧
      Real.log ((1 + a * b) / (1 + a / b)) ≤
        ∫ x, Real.log (q x / p x) ∂unit) ∨
      ((∫⁻ x, ENNReal.ofReal (Real.log (q x / p x)) ∂unit) = ∞ ∧
        (∫⁻ x, ENNReal.ofReal (-Real.log (q x / p x)) ∂unit) < ∞) := by
  sorry

end OMA.S_mo_446585
