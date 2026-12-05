import Mathlib
/-! # q-deformation of the unitary group integral
Source: https://mathoverflow.net/questions/42015

Obstruction for the displayed formula with its classical character integrands. For U(2)
the empty partition and the column (1,1) have characters 1 and det. Any deformed
integral satisfying the proposed identity would in particular satisfy both diagonal
identities below at V = 1. The principal specialization matrix is diag(1,q).
-/
namespace OMA.S_mo_42015
abbrev U := Matrix.unitaryGroup (Fin 2) ℂ
def rho (q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1,q]
theorem main : ∀ q : ℂ, q ≠ 1 → ¬ ∃ I : (U → ℂ) → ℂ,
    I (fun _ => (1 : ℂ) * 1) = 1 / 1 ∧
    I (fun u => (u.val.det) * ((u⁻¹ * (1 : U)).val.det)) =
      (1 : U).val.det / (rho q).det := by sorry
end OMA.S_mo_42015
