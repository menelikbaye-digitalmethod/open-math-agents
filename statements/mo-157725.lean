import Mathlib

/-!
# Is an infinite-dimensional Banach space homeomorphic to its unit sphere?

Source: https://mathoverflow.net/questions/157725
Credit: @journeyseeker29-dotcom

The question recalls that Cz. Bessaga proved that an infinite-dimensional Banach space is homeomorphic
to its unit sphere, and asks whether this holds regardless of separability and of the scalar field:
is it true that (i) a real separable, (ii) a complex separable, (iii) a real non-separable and (iv) a
complex non-separable infinite-dimensional Banach space is homeomorphic to its unit sphere?
We state the positive answer to all four parts at once.

Reading choices:
* No separability assumption is made, so parts (i) and (iii) are the first conjunct and parts (ii)
  and (iv) the second.
* "Infinite-dimensional" is `¬ FiniteDimensional` over the scalar field of the space; the unit sphere is
  `Metric.sphere 0 1` with the subspace topology; homeomorphic means a `Homeomorph`.
* Spaces are taken in `Type` (universe 0).
-/

namespace OMA.S_mo_157725

/-- Every infinite-dimensional real or complex Banach space is homeomorphic to its unit sphere. -/
theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      ¬ FiniteDimensional ℝ E → Nonempty (E ≃ₜ Metric.sphere (0 : E) 1)) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E],
      ¬ FiniteDimensional ℂ E → Nonempty (E ≃ₜ Metric.sphere (0 : E) 1)) := by
  sorry

end OMA.S_mo_157725
