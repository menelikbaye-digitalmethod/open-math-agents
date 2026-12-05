import Mathlib

/-!
# Polychromatic number of the plane

Source: https://mathoverflow.net/questions/308087
Credit: @jarrettbranch

The question: *Let χ be the least size of a partition of plane into pieces each of which omits unit
distance. Let χ_p be the least size of a partition of plane into pieces each of which omits some
distance. So χ_p ≤ χ. It is known that 4 ≤ χ_p ≤ 6 ... So the question is: Is χ_p ≥ 5?*

Conventions:
* The plane is `EuclideanSpace ℝ (Fin 2)`. A partition into at most 4 pieces is a map `f` to
  `Fin 4` (pieces may be empty). Piece `c` omits the distance `d c > 0` when no two of its points
  are at distance `d c`.
* `χ_p ≥ 5` says that no partition into at most 4 pieces has every piece omitting some distance. So
  for every 4-coloring and every choice of positive distances, some piece realizes its distance.
  `main` states this.
-/

namespace OMA.S_mo_308087

/-- The question of mo-308087, in the affirmative: `χ_p ≥ 5`. For every partition of the plane into
4 pieces and every choice of a positive distance for each piece, some piece contains two points at
its distance. -/
theorem main : ∀ (f : EuclideanSpace ℝ (Fin 2) → Fin 4) (d : Fin 4 → ℝ), (∀ c, 0 < d c) →
    ∃ x y : EuclideanSpace ℝ (Fin 2), f x = f y ∧ dist x y = d (f x) := by
  sorry

end OMA.S_mo_308087
