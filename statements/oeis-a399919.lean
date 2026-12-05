import Mathlib

/-!
# The Nieuwland numbers of the dodecahedron and icosahedron

Sources: https://oeis.org/A399919 and https://arxiv.org/html/2609.10788,
equation (3). Each orthonormal frame describes an orthogonal projection
into two coordinates. A scale is feasible when all projected vertices
of the scaled copy lie strictly inside the convex hull of the other
projection, after a possible translation.
-/

namespace OMA.S_oeis_a399919

abbrev Space := Fin 3 → ℝ
abbrev Plane := ℝ × ℝ

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

def Sign (a : ℝ) : Prop := a = 1 ∨ a = -1

def Cyclic (x y z : ℝ) : Set Space :=
  {![x, y, z], ![y, z, x], ![z, x, y]}

def icosahedron : Set Space :=
  {p | ∃ a b : ℝ, Sign a ∧ Sign b ∧ p ∈ Cyclic 0 a (b * phi)}

def dodecahedron : Set Space :=
  {p | (∀ i, Sign (p i)) ∨
    ∃ a b : ℝ, Sign a ∧ Sign b ∧ p ∈ Cyclic 0 (a / phi) (b * phi)}

structure Frame where
  a : Space
  b : Space
  aUnit : dotProduct a a = 1
  bUnit : dotProduct b b = 1
  orthogonal : dotProduct a b = 0

def project (F : Frame) (p : Space) : Plane := (dotProduct F.a p, dotProduct F.b p)

noncomputable def nieuwland (vertices : Set Space) : ℝ :=
  sSup {r | 0 < r ∧ ∃ (F G : Frame) (t : Plane), ∀ p ∈ vertices,
    r • project F p + t ∈ interior (convexHull ℝ (project G '' vertices))}

def rootPolynomial (x : ℝ) : ℝ :=
  2025*x^8 - 11970*x^6 + 17009*x^4 - 9000*x^2 + 2000

theorem main :
    ∃ x : ℝ, IsLeast {y | 0 < y ∧ rootPolynomial y = 0} x ∧
      nieuwland dodecahedron = x ∧ nieuwland icosahedron = x := by
  sorry

end OMA.S_oeis_a399919
