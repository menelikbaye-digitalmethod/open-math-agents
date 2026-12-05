import Mathlib

/-!
# Twisted Rupert passage for convex polyhedra

Source: https://mathoverflow.net/questions/499720
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

One copy of the polyhedron is stationary. A straight tunnel is drilled parallel to the
third axis, with an open cross-section whose closure lies inside the stationary copy's
shadow. While crossing the height range of the stationary copy, the moving copy stays
inside that shadow and avoids the material left after drilling. Its rotation and translation
vary continuously, and the endpoints place the entire copy on opposite sides.
-/

namespace OMA.S_mo_499720

abbrev Space := Fin 3 → ℝ
abbrev Plane := Fin 2 → ℝ

/-- Orthogonal projection to the first two coordinates. -/
def shadowPoint (x : Space) : Plane := fun i => x (Fin.castSucc i)

def height (x : Space) : ℝ := x 2

/-- Passage through a straight bore by continuous orientation-preserving rigid motions. -/
def HasTwistedPassage (P : Set Space) : Prop :=
  ∃ (hole : Set Plane) (low high : ℝ)
    (R : C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)) (b : C(unitInterval, Space)),
    IsOpen hole ∧ hole.Nonempty ∧ closure hole ⊆ interior (shadowPoint '' P) ∧
    IsLeast (height '' P) low ∧ IsGreatest (height '' P) high ∧
    (∀ t, (R t).transpose * R t = 1 ∧ (R t).det = 1) ∧
    let move := fun t x => (R t).mulVec x + b t
    (∀ x ∈ P, height (move 0 x) < low ∧ high < height (move 1 x)) ∧
    (∀ t x, x ∈ P → height (move t x) ∈ Set.Icc low high →
      shadowPoint (move t x) ∈ interior (shadowPoint '' P)) ∧
    (∀ t x, x ∈ P → move t x ∈ P → shadowPoint (move t x) ∈ hole)

theorem main : ∀ vertices : Finset Space,
    let P := convexHull ℝ (vertices : Set Space)
    (interior P).Nonempty → ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.transpose * A = 1 ∧ A.det = 1 ∧ HasTwistedPassage (A.mulVec '' P) := by
  sorry

end OMA.S_mo_499720
