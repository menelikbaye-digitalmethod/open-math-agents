import Mathlib

/-!
# A symmetric Laplacian can obstruct simultaneous triangularization

Source: https://mathoverflow.net/questions/267858

The question asks whether the diagonal mass and damping matrices of a
quadratic eigenvalue problem can be triangularized together with its stiffness
matrix when the latter is exactly symmetric. A two-vertex Laplacian supplies a
counterexample even to simultaneous similarity by an invertible complex matrix.
-/

open Matrix

namespace OMA.S_mo_267858

abbrev RealMatrix := Matrix (Fin 2) (Fin 2) ℝ
abbrev ComplexMatrix := Matrix (Fin 2) (Fin 2) ℂ

def mass : RealMatrix := diagonal ![1, 2]
def damping : RealMatrix := 1
def stiffness : RealMatrix := !![1, -1; -1, 1]

def upperIn (P : ComplexMatrixˣ) (A : RealMatrix) : Prop :=
  ∃ T : ComplexMatrix, T 1 0 = 0 ∧
    A.map Complex.ofReal * (P : ComplexMatrix) = (P : ComplexMatrix) * T

theorem main :
    (∀ i : Fin 2, 0 < mass i i ∧ 0 < damping i i) ∧
    stiffness.PosSemidef ∧
    (∀ i : Fin 2, ∑ j : Fin 2, stiffness i j = 0) ∧
    ¬ ∃ P : ComplexMatrixˣ, upperIn P mass ∧ upperIn P damping ∧ upperIn P stiffness := by
  sorry

end OMA.S_mo_267858
