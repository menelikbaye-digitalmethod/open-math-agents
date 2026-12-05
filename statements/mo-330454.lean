import Mathlib

/-! # Can every set be measurable?
https://mathoverflow.net/questions/330454

The second proposal, with the edit excluding countable spaces. Membership in the
completed sigma algebra is null measurability for the given measure.
-/
namespace OMA.S_mo_330454
open MeasureTheory

theorem main : ∀ (X : Type) [Uncountable X] (m : MeasurableSpace X)
    (μ : @Measure X m) [@IsProbabilityMeasure X m μ],
    ∀ s : Set X, @NullMeasurableSet X m s μ := by sorry

end OMA.S_mo_330454
