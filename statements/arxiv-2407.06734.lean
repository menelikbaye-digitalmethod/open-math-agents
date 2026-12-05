import Mathlib

/-!
# Variation of the centered maximal operator, strengthened conjecture

Source: https://arxiv.org/abs/2407.06734
Credit: @max-otc

Conjecture: for every f : ℝ → ℝ of bounded variation on ℝ (with limits f(∞), f(-∞) at ±∞),
Var(Mf) ≤ Var(f) - (1/2) | |f(∞)| - |f(-∞)| |, where M is the centered Hardy–Littlewood maximal operator.
Conventions: f is a genuine function (pointwise variation, via eVariationOn on univ); Mf(x) is the supremum over r > 0
of the averages of |f| over [x-r, x+r]. The inequality is stated in additive form (Var(Mf) + term ≤ Var f), which is
equivalent since Var f is finite.
Not stated here: the paper's proven theorem for piecewise constant functions, and the discrete counterpart.
-/

namespace OMA.S_arxiv_2407_06734

open MeasureTheory

/-- The centered Hardy–Littlewood maximal function of `|f|`. -/
noncomputable def cmax (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ⨆ r : {r : ℝ // 0 < r}, (1 / (2 * (r : ℝ))) * ∫ y in (x - r)..(x + r), |f y|

theorem main : ∀ f : ℝ → ℝ, BoundedVariationOn f Set.univ → ∀ a b : ℝ,
    Filter.Tendsto f Filter.atTop (nhds a) → Filter.Tendsto f Filter.atBot (nhds b) →
    eVariationOn (cmax f) Set.univ + ENNReal.ofReal (|(|a| - |b|)| / 2) ≤ eVariationOn f Set.univ := by
  sorry

end OMA.S_arxiv_2407_06734
