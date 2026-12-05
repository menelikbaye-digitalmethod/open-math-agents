import Mathlib

/-!
Source: https://mathoverflow.net/questions/324440
Formalization: AI-generated with Codex, submitted by @Genbox.

A cumulative distribution function of a normalized density supported in
(-1,1) equals one on [1,∞). Hence its squared L² integral over that half-line
is infinite. This is an obstruction to the displayed objective as written;
the support and normalization assumptions are represented by the tail value.
-/
namespace OMA.S_mo_324440

open MeasureTheory
open scoped ENNReal

theorem main : ∀ (F : ℝ → ℝ) (hF : ∀ x ≥ 1, F x = 1),
    ∫⁻ x in Set.Ici (1 : ℝ), ENNReal.ofReal ((F x)^2) ∂volume = ∞ := by
  sorry

end OMA.S_mo_324440
