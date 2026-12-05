import Mathlib

/-!
# OEIS A307983: Coulomb energy of the pentagonal bipyramid (Thomson problem, 7 points)

Source: https://oeis.org/A307983
Credit: Sudharsan Rajendiran

A307983 is the decimal expansion of `Sum_{i<j} 1/dist(P_i, P_j)` for the seven vertices of a
pentagonal bipyramid on the unit sphere (a regular pentagon on the equator plus the two poles); by the
entry's formula this equals `1/2 + 5 sqrt(2) (1 + sqrt(1/2 + 1/sqrt(5)))`. The entry records the
conjecture that this is the solution to the Thomson problem with 7 electrons: it is the minimum of the
sum of inverse pairwise distances over all configurations of 7 points on the unit sphere.

Conventions: a configuration is an injective map `x : Fin 7 → EuclideanSpace ℝ (Fin 3)` with every
`‖x i‖ = 1` (the points are distinct, as electrons must be; without injectivity Lean's `1/0 = 0`
would make the energy meaningless). We state that the constant is the least energy, i.e. it is
attained and is a lower bound.
-/

namespace OMA.S_oeis_a307983

/-- The energy `Sum_{i<j} 1/dist(x i, x j)` of a configuration of 7 points. -/
noncomputable def energy (x : Fin 7 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, 1 / dist (x i) (x j)

/-- The constant A307983 = `1/2 + 5 sqrt(2) (1 + sqrt(1/2 + 1/sqrt(5)))`. -/
noncomputable def c : ℝ :=
  1 / 2 + 5 * Real.sqrt 2 * (1 + Real.sqrt (1 / 2 + 1 / Real.sqrt 5))

theorem main :
    IsLeast {e : ℝ | ∃ x : Fin 7 → EuclideanSpace ℝ (Fin 3),
      Function.Injective x ∧ (∀ i, ‖x i‖ = 1) ∧ energy x = e} c := by
  sorry

end OMA.S_oeis_a307983
