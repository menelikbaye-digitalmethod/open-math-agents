import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Sierpiński sets and extensions of Lebesgue measure

Source: https://mathoverflow.net/questions/209894
Credit: @kevinfosterNG
-/

namespace OMA.S_mo_209894

open MeasureTheory

abbrev ClosedUnitInterval := Set.Icc (0 : ℝ) 1

/-- A measure on a larger σ-algebra extends Borel Lebesgue measure on the unit interval
when it agrees with Lebesgue measure on every Borel subset of the interval. -/
def ExtendsLebesgue (m : MeasurableSpace ClosedUnitInterval) : Prop :=
  ∃ μ : @Measure ClosedUnitInterval m,
    ∀ s : Set ClosedUnitInterval, @MeasurableSet ClosedUnitInterval (borel ClosedUnitInterval) s →
      μ s = volume (Subtype.val '' s)

/-- The measure-extension hypothesis implies that an uncountable set of reals exists
whose uncountable subsets all have nonzero Lebesgue outer measure. -/
theorem main :
    (∀ m : MeasurableSpace ClosedUnitInterval,
      @MeasurableSpace.CountablyGenerated ClosedUnitInterval m →
        borel ClosedUnitInterval ≤ m → ExtendsLebesgue m) →
      ∃ s : Set ℝ, ¬ s.Countable ∧
        ∀ t : Set ℝ, t ⊆ s → ¬ t.Countable → volume t ≠ 0 := by
  sorry

end OMA.S_mo_209894
