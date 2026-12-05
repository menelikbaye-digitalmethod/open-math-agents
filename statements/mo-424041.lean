import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic

/-!
# A Gram-matrix test for positive spanning

Source: https://mathoverflow.net/questions/424041
The question asks for an explicit sufficient test on the Gram matrix, without
searching for a real-valued certificate. In the test below, try the finitely
many selections of k rows. For a selected row matrix R with R Rᵀ invertible,
the test projects the all-ones vector onto the kernel of R and checks that every
entry of the resulting vector is positive. The test uses only the Gram matrix.
-/

namespace OMA.S_mo_424041

open Matrix

/-- The projection of the vector of ones onto the kernel of the selected rows. -/
noncomputable def weights {n k : ℕ} (R : Matrix (Fin k) (Fin n) ℝ) : Fin n → ℝ :=
  (fun _ => 1) - R.transpose.mulVec ((R * R.transpose)⁻¹.mulVec
    (R.mulVec (fun _ => 1)))

/-- View the input vectors as the rows of V and their inner products as V Vᵀ. -/
theorem main : ∀ (n k : ℕ) (V : Matrix (Fin n) (Fin k) ℝ) (b : Fin k ↪ Fin n),
    let R := (V * V.transpose).submatrix b id
    (R * R.transpose).det ≠ 0 →
      (∀ i, 0 < weights R i) →
        ∀ x : Fin k → ℝ, (∀ i, 0 ≤ (V.mulVec x) i) → x = 0 := by
  sorry

end OMA.S_mo_424041
