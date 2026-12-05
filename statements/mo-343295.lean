import Mathlib

/-! # Do these Zariski-dense subgroups of complex Chevalley group have non-empty intersection with this Bruhat cell?
https://mathoverflow.net/questions/343295

Test the asserted necessity on the rank-two Chevalley group SL₃. In the
basis given by the columns of P the torus is diagonal, the Borel is upper
triangular and c is the product of the two standard simple reflection lifts.
The equation below says that the integral group element lies in the resulting
conjugated double coset.
-/
namespace OMA.S_mo_343295
abbrev M := Matrix (Fin 3) (Fin 3) ℂ
abbrev GZ := Matrix.SpecialLinearGroup (Fin 3) ℤ
noncomputable def c : M := !![0,0,1; -1,0,0; 0,-1,0]
def borel (U : M) : Prop := U.det = 1 ∧ ∀ i j, j < i → U i j = 0
noncomputable def matC (a : GZ) : M := fun i j => ((a.val i j : ℤ) : ℂ)
theorem main : ∀ (H : Subgroup GZ), H.Normal → H.FiniteIndex →
    ∀ P : M, P.det = 1 → ∃ a ∈ H, ∃ U V : M, borel U ∧ borel V ∧
      matC a * P = P * (U * c * V) := by sorry
end OMA.S_mo_343295
