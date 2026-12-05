import Mathlib

/-!
# Volume difference in random approximation of a polytope

Source: https://mathoverflow.net/questions/248757

Let K be a convex polytope in real d-dimensional space, and let p be a positive
probability mass function on its vertices. Take n independent draws with this
law and form the convex hull of the drawn vertices. The source asks for a
bound on the expected fraction of the volume of K missed by the drawn hull,
or for a tail estimate for that fraction.

Formalization notes:
* The injective list v ranges over exactly the extreme points of its convex
  hull K. The ratio presupposes positive volume, as in the source.
* An ordered draw is a function a from the sample indices to the vertex
  indices. Its probability is the product of the masses p (a j).
* The expectation is the finite sum of the resulting relative volume loss
  weighted by these probabilities. Volume is d-dimensional Lebesgue measure.

The theorem gives the expectation bound ∑ i, (1 - p i) ^ n. A disproof would
exhibit a polytope and sampling law whose expected fraction exceeds this bound.
-/

namespace OMA.S_mo_248757

open MeasureTheory

noncomputable def missingFraction {d m n : ℕ} (v : Fin m → Fin d → ℝ)
    (a : Fin n → Fin m) : ℝ :=
  let K := convexHull ℝ (Set.range v)
  (volume (K \ convexHull ℝ (Set.range (v ∘ a)))).toReal / (volume K).toReal

theorem main : ∀ (d m n : ℕ) (v : Fin m → Fin d → ℝ) (p : Fin m → ℝ),
    Function.Injective v →
    Set.range v = Set.extremePoints ℝ (convexHull ℝ (Set.range v)) →
    0 < volume (convexHull ℝ (Set.range v)) →
    (∀ i, 0 < p i) →
    (∑ i, p i) = 1 →
    (∑ a : Fin n → Fin m, (∏ j, p (a j)) * missingFraction v a) ≤
      ∑ i, (1 - p i) ^ n := by
  sorry

end OMA.S_mo_248757
