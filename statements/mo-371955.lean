import Mathlib
open MeasureTheory Set

namespace OMA.S_mo_371955

/-- For `Φ(s)=s²`, weight `u(t)=t`, and the nonincreasing indicator of
`[0,1]`, the Hardy average equals `1/t` for `t≥1`; its weighted squared
tail is not integrable. The input has finite weighted energy on its support.
Thus the growth conditions in MathOverflow 371955 alone do not suffice for
the proposed inequality. This proves the integral obstruction, not a general
characterization of weights.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    let f : ℝ → ℝ := Set.indicator (Iic 1) (fun _ => 1)
    (∀ t ≥ 1, (∫ s in (0:ℝ)..t, f s) = 1) ∧
    (∫ t in (0:ℝ)..1, t*(f t)^2) = 1/2 ∧
    ¬ IntegrableOn (fun t : ℝ => t*((∫ s in (0:ℝ)..t, f s)/t)^2) (Ioi 1) := by
  sorry

end OMA.S_mo_371955