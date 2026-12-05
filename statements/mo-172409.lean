import Mathlib

/-!
# Convex hull of a discrete set of points

Source: https://mathoverflow.net/questions/172409
Credit: @marcusbuffett
-/

namespace OMA.S_mo_172409

open scoped BigOperators

open MeasureTheory ProbabilityTheory Set

/-- The hull of the selected points. This includes the empty set and
lower-dimensional hulls. -/
def sampleHull {V Ω : Type*} (loc : V → EuclideanSpace ℝ (Fin 2))
    (draw : V → Ω → Bool) (ω : Ω) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (loc '' {i | draw i ω = true})

open Classical in
/-- The distribution of the hull, for a finite planar grid or any finite
configuration of distinct points. Each extreme point must be selected,
each point outside the hull must be omitted, and the others are unrestricted.
Summing these masses over hulls with the same statistic gives its distribution. -/
theorem main : ∀ {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    (loc : V → EuclideanSpace ℝ (Fin 2)), Function.Injective loc →
    ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (draw : V → Ω → Bool)
      (p : ℝ), (∀ i, Measurable (draw i)) → iIndepFun draw μ →
      (∀ i, μ.real (draw i ⁻¹' {true}) = p) →
      ∀ S : Finset V, let H := convexHull ℝ (loc '' (S : Set V))
        μ.real {ω | sampleHull loc draw ω = H} =
          ∏ i : V, if loc i ∈ H.extremePoints ℝ then p
            else if loc i ∉ H then 1 - p else 1 := by
  sorry

end OMA.S_mo_172409
