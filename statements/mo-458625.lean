import Mathlib
/-! # Geometric multiplication in the gauge groupoid of the double cover of SO(3)
https://mathoverflow.net/questions/458625

Use the quaternionic model of SO(4) from the question. Represent objects by
antipodal pairs of points on the unit 3-sphere. The graph of gauge composition
is the image of the graph of pair-groupoid composition under the cover.
-/
namespace OMA.S_mo_458625
abbrev H := Quaternion ℝ
abbrev Sphere := {q : H // Quaternion.normSq q = 1}
noncomputable def rot (x y : Sphere) (v : H) : H := x.val * v * y.val⁻¹
def ProductGraph (F G K : H → H) : Prop :=
  ∃ a b c : Sphere, F = rot a b ∧ G = rot b c ∧ K = rot a c
/-- For composable rotations the product is the first rotation followed by
right Clifford translation by the image of the north pole under the second. -/
theorem main : ∀ (x y u z : Sphere) (K : H → H),
  (y.val = u.val ∨ y.val = -u.val) →
  (ProductGraph (rot x y) (rot u z) K ↔
    ∀ v, K v = rot x y v * rot u z 1) := by sorry
end OMA.S_mo_458625
