import Mathlib
/-! # Totally complex submanifolds in quaternionic Kaehlerian manifolds
https://mathoverflow.net/questions/94521

We work in the flat quaternionic Kähler space ℍ², with its constant bundle of left imaginary multiplications. Real linear subspaces are embedded submanifolds with the same tangent space at every point. -/
namespace OMA.S_mo_94521
noncomputable section
abbrev H := Quaternion ℝ
abbrev V := H × H
def I : H := ⟨0,1,0,0⟩
def dot (p q : H) : ℝ := p.re*q.re + p.imI*q.imI + p.imJ*q.imJ + p.imK*q.imK
def metric (x y : V) := dot x.1 y.1 + dot x.2 y.2
def act (q : H) (x : V) : V := (q*x.1,q*x.2)
def unitImag (q : H) := q.re = 0 ∧ dot q q = 1
def stable (q : H) (P : Submodule ℝ V) := ∀ x ∈ P, act q x ∈ P
/-- Every imaginary structure perpendicular to the adapted structure sends tangents into normals. -/
def total (P : Submodule ℝ V) := ∃ a : H, unitImag a ∧ stable a P ∧ ∀ b : H, b.re = 0 → dot a b = 0 → ∀ x ∈ P, ∀ y ∈ P, metric (act b x) y = 0

theorem main : ∃ P L : Submodule ℝ V,
    (∀ x : V, x ∈ P ↔ x.2 = 0 ∧ x.1.imJ = 0 ∧ x.1.imK = 0) ∧
    (∀ x : V, x ∈ L ↔ x.2 = 0) ∧ stable I P ∧ total P ∧ stable I L ∧ ¬ total L := by sorry
end
end OMA.S_mo_94521
