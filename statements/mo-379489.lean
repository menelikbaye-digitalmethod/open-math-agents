import Mathlib

/-!
# The Kakeya dimension conjecture with an integrable choice of segments

Source: https://mathoverflow.net/questions/379489

The second question considers adding local integrability to the choice of a segment's
initial point in each direction. On the compact direction sphere this is integrability
against surface measure. The range uses the values in every direction, including
those on a set of surface measure zero.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_379489

open MeasureTheory
open scoped ENNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Direction (n : ℕ) := Metric.sphere (0 : Space n) 1

/-- The union of the unit segments selected by the map of initial points. -/
def kakeyaSet {n : ℕ} (c : Direction n → Space n) : Set (Space n) :=
  Set.range fun p : Direction n × Set.Icc (0 : ℝ) 1 =>
    c p.1 + (p.2 : ℝ) • (p.1 : Space n)

/-- An integrable Kakeya choice has full-dimensional image. -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n → ∀ c : Direction n → Space n,
      Integrable c (volume : Measure (Space n)).toSphere →
      dimH (kakeyaSet c) = (n : ℝ≥0∞) := by
  sorry

end OMA.S_mo_379489
