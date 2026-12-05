import Mathlib

/-!
# Twin circles in a quadrilateral

Source: https://mathoverflow.net/questions/477497
Credit: @LordMike

'The circumcenters of the four triangles of a complete quadrilateral along with the two points of
completion form two congruent circles (in black). [...] Update: These two circles are congruent to
the Steiner circle (circle $GHIJ$).'

Reading used here: the plane is `EuclideanSpace ℝ (Fin 2)`. `A B C D` is the quadrilateral and the
points of completion are `E` (on lines `AB` and `CD`) and `F` (on lines `AD` and `BC`). The four
side lines cut out the four triangles `EAD`, `EBC`, `FAB`, `FCD`, all nondegenerate (so the four
lines are in general position: pairwise non-parallel, no three concurrent). `O₁ O₂ O₃ O₄` are their
circumcentres, given as points equidistant from the three vertices. The claim: there is a circle
through `E`, `O₁`, `O₂` (the two triangles with vertex `E`), a circle through `F`, `O₃`, `O₄`, and a
circle through `O₁ O₂ O₃ O₄` (the Steiner, or Miquel, circle of the complete quadrilateral), and
the three circles have the same radius `R`. The question in the source asks for the name of these
circles; the statement here is the geometric fact it asserts, including the update.
-/

namespace OMA.S_mo_477497

theorem main : ∀ (A B C D E F O₁ O₂ O₃ O₄ : EuclideanSpace ℝ (Fin 2)),
    E ∈ line[ℝ, A, B] → E ∈ line[ℝ, C, D] → F ∈ line[ℝ, A, D] → F ∈ line[ℝ, B, C] →
    AffineIndependent ℝ ![E, A, D] → AffineIndependent ℝ ![E, B, C] →
    AffineIndependent ℝ ![F, A, B] → AffineIndependent ℝ ![F, C, D] →
    (dist O₁ E = dist O₁ A ∧ dist O₁ E = dist O₁ D) → (dist O₂ E = dist O₂ B ∧ dist O₂ E = dist O₂ C) →
    (dist O₃ F = dist O₃ A ∧ dist O₃ F = dist O₃ B) → (dist O₄ F = dist O₄ C ∧ dist O₄ F = dist O₄ D) →
    ∃ X Y Z : EuclideanSpace ℝ (Fin 2), ∃ R : ℝ,
      dist X E = R ∧ dist X O₁ = R ∧ dist X O₂ = R ∧ dist Y F = R ∧ dist Y O₃ = R ∧ dist Y O₄ = R ∧
      dist Z O₁ = R ∧ dist Z O₂ = R ∧ dist Z O₃ = R ∧ dist Z O₄ = R := by
  sorry

end OMA.S_mo_477497
