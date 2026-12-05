import Mathlib

/-!
Source: https://mathoverflow.net/questions/284505
Formalization: AI-generated with Codex, submitted by @Genbox.

The Dirac distribution at zero is a measure: its mass on [0,1] is 1,
while its mass on (0,1) is 0. This answers the endpoint example using the
measure interpretation; integration of arbitrary distributions is not claimed.
-/

open MeasureTheory Set

namespace OMA.S_mo_284505

theorem main :
    Measure.dirac (0 : ℝ) (Icc 0 1) = 1 ∧
    Measure.dirac (0 : ℝ) (Ioo 0 1) = 0 ∧
    (∫ x, (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x ∂(Measure.dirac 0)) = 1 ∧
    (∫ x, (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x ∂(Measure.dirac 0)) = 0 := by
  sorry

end OMA.S_mo_284505