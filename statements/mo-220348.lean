import Mathlib

/-!
# Six planar locations with no equal-distance meeting schedule

Source: https://mathoverflow.net/questions/220348

The question asks whether three meeting locations always suffice to equalize
the total Euclidean distance traveled by six people. There are six distinct
planar locations for which every nonempty finite schedule fails. In particular,
three or four meetings cannot always equalize the totals.
-/

open scoped BigOperators

namespace OMA.S_mo_220348

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem main :
    ∃ s : Fin 6 → Plane, Function.Injective s ∧
      ∀ (n : ℕ), 0 < n → ∀ p : Fin n → Plane,
        ¬ ∀ i j : Fin 6,
          (∑ k, dist (p k) (s i)) = ∑ k, dist (p k) (s j) := by
  sorry

end OMA.S_mo_220348
