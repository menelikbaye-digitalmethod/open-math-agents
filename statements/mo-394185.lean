import Mathlib

/-!
# Maximum of commutator equation measure on a closed normal subgroup

Source: https://mathoverflow.net/questions/394185
-/

namespace OMA.S_mo_394185

open MeasureTheory

/-- Group commutator `[x, y] := x⁻¹ * y⁻¹ * x * y`. -/
def comm {G : Type*} [Group G] (x y : G) : G := x⁻¹ * y⁻¹ * x * y

/-- For a closed normal subgroup `N` of a compact Hausdorff topological group `G`,
the normalized Haar measure on `N × N` of `{(ξ, η) | [[ξ * g, y], η] = 1}`
is maximized at `g = 1`. -/
theorem main :
    ∀ (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
      [IsTopologicalGroup G] (N : Subgroup G), IsClosed (N : Set G) → N.Normal →
      ∀ [MeasurableSpace (N × N)] [BorelSpace (N × N)]
        (μ : Measure (N × N)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
        (y g : G),
        μ {p : N × N | comm (comm ((p.1 : G) * g) y) (p.2 : G) = 1} ≤
          μ {p : N × N | comm (comm (p.1 : G) y) (p.2 : G) = 1} := by
  sorry

end OMA.S_mo_394185
