import Mathlib

/-! # Is there a combinatorial analogue of the Kazdan Warner theorem?
https://mathoverflow.net/questions/118450

Counterexample on the unit two-sphere (Euler characteristic two). We even allow
arbitrary positive corner angles and arbitrary finite incidence data, a relaxation
containing the vertex and angle data of every metric triangulation.
-/
namespace OMA.S_mo_118450
abbrev Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
noncomputable def prescribed (p x : Sphere) : ℝ := if x = p then 3 * Real.pi else 0
structure AngleData where
  vertices : Finset Sphere
  corners : ℕ
  vertex : Fin corners → Sphere
  incident : ∀ i, vertex i ∈ vertices
  angle : Fin corners → ℝ
  positive : ∀ i, 0 < angle i
noncomputable def AngleData.deficit (D : AngleData) (x : Sphere) : ℝ :=
  if x ∈ D.vertices then 2 * Real.pi - ∑ i : Fin D.corners, (if D.vertex i = x then D.angle i else 0) else 0

theorem main : ∃ p : Sphere, 0 < prescribed p p ∧ (∀ x, x ≠ p → prescribed p x = 0) ∧
    ¬ ∃ D : AngleData, p ∈ D.vertices ∧ D.deficit p = prescribed p p := by sorry
end OMA.S_mo_118450
