import Mathlib

/-! # When are Hilbert schemes connected by piecewise smooth curves?
https://mathoverflow.net/questions/157527

We exhibit the Hilbert scheme of lines (polynomial t+1) in projective
3-space over ℂ, in its Grassmannian model Gr(2,4). This Grassmannian is
irreducible, so the component is the whole space. A flag of dimensions
1 and 3 describes a smooth projective line on it: its points are the
intermediate planes, i.e. projective points of the two-dimensional quotient.
We give a chain of two such lines with a specified common point.
-/
namespace OMA.S_mo_157527
abbrev V := Fin 4 → ℂ
abbrev Plane := {U : Submodule ℂ V // Module.finrank ℂ U = 2}
def OnPencil (U W : Plane) : Prop := ∃ A B : Submodule ℂ V,
  Module.finrank ℂ A = 1 ∧ Module.finrank ℂ B = 3 ∧
  A ≤ U.val ∧ U.val ≤ B ∧ A ≤ W.val ∧ W.val ≤ B

theorem main : ∀ U W : Plane, ∃ M : Plane, OnPencil U M ∧ OnPencil M W := by sorry
end OMA.S_mo_157527
