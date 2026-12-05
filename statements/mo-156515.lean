import Mathlib

/-! Source: https://mathoverflow.net/questions/156515, identifiability from
exact minimum unit-flow costs. -/

namespace OMA.S_mo_156515

/-- An even strictly convex edge cost. -/
noncomputable def edgeCost (x : ℝ) : ℝ := |x| + x ^ 2 / 10

/-- Costs for all adjacent vertex pairs of a triangle with edge weights
a on 01, b on 12, and c on 02. The parameter splits one unit between
the direct edge and the path of length two, allowing signed flows. -/
def CostData (a b c u v z : ℝ) : Prop :=
  IsLeast (Set.range (fun t => a * edgeCost (1 - t) + (b + c) * edgeCost t)) u ∧
  IsLeast (Set.range (fun t => b * edgeCost (1 - t) + (a + c) * edgeCost t)) v ∧
  IsLeast (Set.range (fun t => (a + b) * edgeCost (1 - t) + c * edgeCost t)) z

/-- Do the three minimum unit-flow costs identify all positive weights even
when the graph and strictly convex cost function are known? -/
theorem main : ∀ (a b c a' b' c' : ℝ),
    0 < a → 0 < b → 0 < c → 0 < a' → 0 < b' → 0 < c' →
    (∃ u v z, CostData a b c u v z ∧ CostData a' b' c' u v z) →
    (a, b, c) = (a', b', c') := by sorry

end OMA.S_mo_156515
