import Mathlib

/-!
# The measure-theoretic product of outer regular Radon measures
Source: https://mathoverflow.net/questions/447606

With the product defined by iterated integration, outer regularity can fail
for locally compact Hausdorff spaces without second countability. Use
counting measure on the discrete real line and Lebesgue measure on the
usual real line. The diagonal has product measure zero, yet every open
superset of the diagonal has infinite product measure.
-/

open MeasureTheory

namespace OMA.S_mo_447606

theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
      [LocallyCompactSpace X] [LocallyCompactSpace Y] [T2Space X] [T2Space Y]
      [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
      [BorelSpace (X × Y)]
      (μ : Measure X) (ν : Measure Y) [SFinite ν],
      μ.Regular → ν.Regular → (μ.prod ν).OuterRegular := by
  sorry

end OMA.S_mo_447606
