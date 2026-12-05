import Mathlib

/-!
# Weighted isodiametric problem

Source: https://mathoverflow.net/questions/484748
Credit: Sudharsan Rajendiran

The question asks, among all plane regions `R` of diameter `1`, for a maximiser of
`∬_R d(x, ∂R) dx`. The asker computes that the disc of radius `1/2` gives `π/24`, remarks
that the Reuleaux triangle gives less, and says that it seems likely that the disc is the
solution. We state this suggested answer: every plane region of diameter at most `1`
satisfies `∬_R d(x, ∂R) dx ≤ π/24` (the value attained by the disc).

Conventions:
* the plane is `EuclideanSpace ℝ (Fin 2)` with Lebesgue measure `volume`;
* a region is a bounded measurable set `R` (boundedness is needed because `Metric.diam` of
  an unbounded set is `0` in Mathlib); allowing diameter `≤ 1` instead of `= 1` gives an
  equivalent statement, since scaling by `t` multiplies the integral by `t ^ 3`;
* `d(x, ∂R)` is `Metric.infDist x (frontier R)`.
-/

namespace OMA.S_mo_484748

open MeasureTheory

/-- The weighted area `∬_R d(x, ∂R) dx` of a plane set `R`. -/
noncomputable def weightedArea (R : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ∫ x in R, Metric.infDist x (frontier R)

/-- The disc maximises the weighted area among plane regions of diameter at most `1`. -/
theorem main :
    ∀ R : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet R → Bornology.IsBounded R →
      Metric.diam R ≤ 1 → weightedArea R ≤ Real.pi / 24 := by
  sorry

end OMA.S_mo_484748
