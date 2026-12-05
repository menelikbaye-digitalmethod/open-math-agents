import Mathlib

/-!
# Unit triangles with vertices on circles

Source: https://mathoverflow.net/questions/26719
Credit: @yhay81

The question asks to characterize the triples `c₁, c₂, c₃` of circles in the plane for which
there are infinitely many equilateral triangles `a₁a₂a₃` of side `1` with `aᵢ ∈ cᵢ`, and in
particular asks: are there such triples in which the circles are neither congruent (equal
radii) nor concentric?

Stated here: the particular question, read as "the three circles do not all have the same
radius, and do not all have the same center". The plane is `ℂ`, a circle is
`Metric.sphere o r` with `r > 0`, and a unit equilateral triangle is a triple of points with
all three mutual distances equal to `1`. A comment on the question answers it positively with
a degenerate example: any circle `c₁` together with `c₂ = c₃` the unit circle centred at a
point of `c₁`.

Not stated here: the general characterization of all such triples.
-/

namespace OMA.S_mo_26719

/-- There are three circles, not all of the same radius and not all concentric, carrying
infinitely many unit equilateral triangles with one vertex on each circle. -/
theorem main : ∃ (o : Fin 3 → ℂ) (r : Fin 3 → ℝ), (∀ i, 0 < r i) ∧
    ¬ (r 0 = r 1 ∧ r 1 = r 2) ∧ ¬ (o 0 = o 1 ∧ o 1 = o 2) ∧
    {a : Fin 3 → ℂ | (∀ i, a i ∈ Metric.sphere (o i) (r i)) ∧
      dist (a 0) (a 1) = 1 ∧ dist (a 1) (a 2) = 1 ∧ dist (a 2) (a 0) = 1}.Infinite := by
  sorry

end OMA.S_mo_26719
