import Mathlib

/-!
# A small planar set containing a large family of curves

Source: https://mathoverflow.net/questions/141353
Credit: @ssepic

Background from the post: Besicovitch and Rado constructed a compact connected plane set of
measure zero containing circles of all radii `r ∈ (0, 1]`; and by Holsztyński, Kuperberg and
Mycielski there is a nowhere-dense compact connected plane set containing a translated image of
the boundary of every compact convex set of diameter at most one.

The question: "Is there a compact connected plane set of measure zero containing a translated
image of the boundary of every compact convex set of diameter at most one?"

Formalization notes:
* The plane is `EuclideanSpace ℝ (Fin 2)` with its Euclidean distance (used by `Metric.diam`)
  and Lebesgue measure `volume`.
* "Measure zero" is `volume K = 0`; "connected" is `IsConnected K` (nonempty and
  preconnected).
* The boundary of `C` is `frontier C`; a translated image of it is `(· + v) '' frontier C`.
* The statement is the affirmative answer.
-/

namespace OMA.S_mo_141353

open MeasureTheory

/-- There is a compact connected null set in the plane containing a translate of the boundary
of every compact convex set of diameter at most `1`. -/
theorem main :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K ∧ IsConnected K ∧ volume K = 0 ∧
      ∀ C : Set (EuclideanSpace ℝ (Fin 2)), IsCompact C → Convex ℝ C → Metric.diam C ≤ 1 →
        ∃ v : EuclideanSpace ℝ (Fin 2), (· + v) '' frontier C ⊆ K := by
  sorry

end OMA.S_mo_141353
