import Mathlib
/-! # De Rham cohomology of a 7-dimensional compact locally homogeneous manifold
https://mathoverflow.net/questions/485493

The asserted compact quotient cannot exist.  In the affine model
(SL(2,C) ⋉ C^2)/(SU(2)) = (SL(2,C)/SU(2)) × C^2, compactness would give a
compact fundamental set for the left action of the arithmetic group.  The
following proposition states the stronger fact that no subgroup of the full
Gaussian special linear group has such a compact fundamental set.  Thus it
applies in particular to every principal congruence subgroup appearing in
the question, and the proposed compact manifold whose de Rham cohomology is
asked for is not defined. -/
namespace OMA.S_mo_485493
abbrev V := Fin 2 → ℂ
abbrev S := Matrix.SpecialLinearGroup (Fin 2) ℂ
abbrev D := Matrix.SpecialLinearGroup (Fin 2) GaussianInt
abbrev mat (d : D) := d.val.map GaussianInt.toComplex
theorem main : ∀ H : Subgroup D, ¬ (∃ C : Set (S × V), IsCompact C ∧ ∀ x : S × V, ∃ y ∈ C, ∃ d : H, ∃ u : Fin 2 → GaussianInt, y.1.val = mat d.val * x.1.val ∧ y.2 = (mat d.val).mulVec x.2 + fun i ↦ GaussianInt.toComplex (u i)) := by sorry
end OMA.S_mo_485493
