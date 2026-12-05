import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Elementary generators for automorphisms of a Smith form

Source: https://mathoverflow.net/questions/75127

The question asks whether the listed elementary pairs generate the automorphisms of
an integral Smith form, and explicitly singles out the case with diagonal entries 1 and 5.
Here no swap is admissible. The generating set consists of the left components of the
two sign changes and the two transvections, with the inverse transvections included.
Each left component uniquely determines the right component in the equation below.
-/

namespace OMA.S_mo_75127

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

def smithForm : Mat := !![1, 0; 0, 5]

def elementary : Set Mat :=
  {!![-1, 0; 0, 1], !![1, 0; 0, -1],
   !![1, 1; 0, 1], !![1, -1; 0, 1],
   !![1, 0; -5, 1], !![1, 0; 5, 1]}

theorem main : ∀ P Q : Mat, IsUnit P.det → IsUnit Q.det →
    P * smithForm * Q = smithForm → P ∈ Submonoid.closure elementary := by
  sorry

end OMA.S_mo_75127
