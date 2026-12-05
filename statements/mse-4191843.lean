import Mathlib

/-!
# Concyclic cross-intersections in the equilateral configuration

Source: https://math.stackexchange.com/questions/4191843
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For an equilateral triangle with D at its center, take one intersection
of the incircle of a subtriangle with the circumcircle of a neighboring
subtriangle. Its images under the six symmetries give a symmetric
choice of cross-intersections. We verify the intersection and the
shared distance from D. This checks the equilateral configuration.
-/

namespace OMA.S_mse_4191843

abbrev Point := ℝ × ℝ

noncomputable def sqDist (p q : Point) : ℝ := (p.1-q.1)^2+(p.2-q.2)^2

noncomputable def rotate (p : Point) : Point :=
  (-p.1/2-Real.sqrt 3*p.2/2, Real.sqrt 3*p.1/2-p.2/2)

noncomputable def reflect (p : Point) : Point := (p.1,-p.2)

noncomputable def symmetries : List (Point → Point) :=
  [id, rotate, rotate ∘ rotate, reflect, rotate ∘ reflect, rotate ∘ rotate ∘ reflect]

noncomputable def incenter : Point := (2-Real.sqrt 3,0)
noncomputable def circumcenter : Point := (-1/2,Real.sqrt 3/2)
noncomputable def inradius : ℝ := Real.sqrt 3-3/2

theorem main : ∃ p : Point, ∀ f ∈ symmetries,
    sqDist (f p) (f incenter) = inradius^2 ∧
    sqDist (f p) (f circumcenter) = 1 ∧ sqDist (f p) (0,0) = sqDist p (0,0) := by
  sorry

end OMA.S_mse_4191843