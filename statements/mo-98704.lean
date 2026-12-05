import Mathlib

/-!
# Symmetrizing a mixed tensor representation can destroy multiplicativity

Source: https://mathoverflow.net/questions/98704
Credit: @marcusbuffett
-/

namespace OMA.S_mo_98704

open Matrix
open scoped Kronecker

noncomputable def averaged (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (2 : ℂ)⁻¹ • ((U ⊗ₖ U.map star) + (U.map star ⊗ₖ U))

/-- For two tensor factors, averaging over the permutations is the
average of the two displayed Kronecker products, even on diagonal unitaries. -/
theorem main :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ,
      U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1 ∧
      averaged (U * U) ≠ averaged U * averaged U := by
  sorry

end OMA.S_mo_98704
