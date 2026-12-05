import Mathlib

/-!
# Mordell's theorem on rational quadrilaterals: five points in the plane

Source: https://mathoverflow.net/questions/342018
-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

Question (Peter Kropholler, MathOverflow 342018, 2019). Mordell proved that for any `ε` and any
quadrilateral in the Euclidean plane there is an `ε`-close quadrilateral whose sides and diagonals
are rational. Does this break down for five points in the plane? And if so, then what about five
points in 3-space?

`main` states the affirmative answer to the first question: it breaks down. That is, there are five
points in the plane and an `ε > 0` such that every five points of the plane, each within `ε` of the
corresponding given point, have an irrational distance between two of them. A disproof is the
five-point analogue of Mordell's theorem: every five points in the plane can, for every `ε > 0`, be
moved by less than `ε` each to five points whose ten mutual distances are all rational. The second
question depends on the answer to the first and is not formalized.

Conventions:
* The plane is `EuclideanSpace ℝ (Fin 2)` with its euclidean distance. Five points are a map
  `Fin 5 → EuclideanSpace ℝ (Fin 2)` (labelled, coincidences allowed). Requiring distinct points
  changes nothing: a witness can be moved slightly to distinct points, with `ε` shrunk below half
  of their smallest mutual distance, and then all nearby points are distinct as well.
* `ε`-close means that each point moves by a distance less than `ε`.
* A distance `d` is rational when `d = (t : ℝ)` for some `t : ℚ`.
-/

namespace OMA.S_mo_342018

/-- All mutual distances of the five points `p` are rational. -/
def AllDistancesRational (p : Fin 5 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i j : Fin 5, ∃ t : ℚ, dist (p i) (p j) = (t : ℝ)

/-- Some five points in the plane have an `ε`-neighbourhood containing no five points whose mutual
distances are all rational. -/
theorem main :
    ∃ p : Fin 5 → EuclideanSpace ℝ (Fin 2), ∃ ε : ℝ, 0 < ε ∧
      ∀ p' : Fin 5 → EuclideanSpace ℝ (Fin 2), (∀ i, dist (p' i) (p i) < ε) →
        ¬ AllDistancesRational p' := by
  sorry

end OMA.S_mo_342018
