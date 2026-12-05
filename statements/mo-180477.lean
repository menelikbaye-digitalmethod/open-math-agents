import Mathlib

/-!
# Completion of the set of subsets with half volume

Source: https://mathoverflow.net/questions/180477
Credit: @JeremyDevs

Question (MathOverflow 180477). Let `X` be a measure space with finite total measure `|X|` and
`f : X → ℝ` a function. Under what condition on `X` and `f` does there exist a subset `Y ⊆ X`
with `|Y| = |X| / 2` and `∫_Y f = inf_{|Z| = |X|/2} ∫_Z f`?

The accepted answer: look at a real `r` such that the set `Y` of points where `f` is below `r`
has measure exactly `|X| / 2`; this `Y` works. `main` states this sufficient condition: if some
sublevel set `{x | f x < r}` has measure `|X| / 2`, then that set attains the infimum of
`∫_Z f` over all measurable `Z` with `|Z| = |X| / 2`.

Conventions:
* `X` carries a finite measure `μ` (`IsFiniteMeasure`), `|Z|` is `μ Z` (in `ℝ≥0∞`), and
  `|X| / 2` is `μ Set.univ / 2`.
* `f` is measurable and integrable, so all the integrals `∫ x in Z, f x ∂μ` are genuine
  (Bochner) integrals; subsets are measurable sets.
* Attaining the infimum is stated as `∫_Y f ≤ ∫_Z f` for every admissible `Z`, with `Y` itself
  admissible.
-/

namespace OMA.S_mo_180477

open MeasureTheory

/-- If a sublevel set of `f` has half the total measure, it minimizes `∫_Z f` among sets of half
measure; in particular the infimum is attained. -/
theorem main : ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ), Measurable f → Integrable f μ → ∀ r : ℝ, μ {x | f x < r} = μ Set.univ / 2 →
      ∃ Y : Set X, Y = {x | f x < r} ∧ MeasurableSet Y ∧ μ Y = μ Set.univ / 2 ∧
        ∀ Z : Set X, MeasurableSet Z → μ Z = μ Set.univ / 2 →
          ∫ x in Y, f x ∂μ ≤ ∫ x in Z, f x ∂μ := by
  sorry

end OMA.S_mo_180477
