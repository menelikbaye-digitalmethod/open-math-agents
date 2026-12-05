import Mathlib

namespace OMA.S_mo_39255

/-- https://mathoverflow.net/questions/39255
For any invertible base matrix B (in particular B = A + N in the
question), adding the dyadic matrix with constant-one column reduces its
determinant to the determinant of a 1 by 1 matrix. This finite-dimensional
identity makes no claim about continuum limits or singular base matrices. -/
theorem main : ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (hB : IsUnit B.det),
    (B + Matrix.replicateCol Unit (fun _ : Fin n => (1 : ℂ)) * Matrix.replicateRow Unit v).det =
    B.det * ((1 : Matrix Unit Unit ℂ) + Matrix.replicateRow Unit v * B⁻¹ *
      Matrix.replicateCol Unit (fun _ : Fin n => (1 : ℂ))).det := by
  sorry

end OMA.S_mo_39255
