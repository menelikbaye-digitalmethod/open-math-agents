import Mathlib

/-!
# Local path connectedness of the zeros of a continuous family of holomorphic maps

Source: https://mathoverflow.net/questions/345988
Credit: @harryxo

Let W be an open ball centered at the origin in ℂⁿ and let P be a continuous map
from [0, 1] × W to ℂⁿ. Suppose each slice is holomorphic with a finite,
nonempty zero set, and every zero persists locally in the sense that every
neighborhood of that zero contains a zero in every sufficiently nearby slice.
The theorem `main` states that the total zero set is locally path connected.
A disproof would exhibit a family satisfying the hypotheses whose zero set
fails local path connectedness.

Formalization notes:
* The domain and target use the Euclidean norm on ℂⁿ. A positive radius
  specifies W, and its relative compactness follows from finite dimension.
* A slice is holomorphic on W when it agrees there with an ambient function
  complex differentiable on W. The ambient function can be defined arbitrarily
  outside W, since W is open.
* Nearby times range over the subtype [0, 1], so persistence applies at the
  endpoints using the relative topology on the interval.
* The total zero set carries the subspace topology from [0, 1] × W.
-/

namespace OMA.S_mo_345988

abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)

abbrev Ball (n : ℕ) (r : ℝ) := Metric.ball (0 : Space n) r

theorem main : ∀ (n : ℕ) (r : ℝ) (hr : 0 < r)
    (P : C(Set.Icc (0 : ℝ) 1 × Ball n r, Space n))
    (holomorphic : ∀ t, ∃ f : Space n → Space n,
      DifferentiableOn ℂ f (Ball n r) ∧ ∀ z : Ball n r, f z = P (t, z))
    (finite_nonempty : ∀ t, ({z : Ball n r | P (t, z) = 0} : Set (Ball n r)).Finite ∧
      ({z : Ball n r | P (t, z) = 0} : Set (Ball n r)).Nonempty)
    (persists : ∀ (s : Set.Icc (0 : ℝ) 1) (z : Ball n r), P (s, z) = 0 →
      ∀ ε > 0, ∃ δ > 0, ∀ t : Set.Icc (0 : ℝ) 1, dist t s < δ →
        ∃ w : Ball n r, P (t, w) = 0 ∧ dist w z < ε),
    LocallyPathConnectedSpace {p : Set.Icc (0 : ℝ) 1 × Ball n r // P p = 0} := by
  sorry

end OMA.S_mo_345988
