import Mathlib

open Matrix

namespace OMA.S_mo_296469

/-- Two 2-adic lattices with T acting by nonsingular matrices. The target
diagonal action represents the sum of the two distinguished linear factors
T - 2 and T - 4. A quasi-isomorphism to it need not give the same reduction
even up to isomorphism of the resulting T-actions. -/
theorem main :
    ∃ (M D P : Matrix (Fin 2) (Fin 2) ℤ_[2]),
      D = diagonal ![2, 4] ∧ M.det ≠ 0 ∧ D.det ≠ 0 ∧
      (M.map PadicInt.toZMod) ^ 2 = 0 ∧
      P * M = D * P ∧
      Function.Injective (fun x => P *ᵥ x) ∧
      (∀ x : Fin 2 → ℤ_[2], ∃ b : Fin 2, ∃ y : Fin 2 → ℤ_[2],
        x = ![(b.val : ℤ_[2]), 0] + P *ᵥ y) ∧
      ¬ (∃ e : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2),
          ∀ x, e ((M.map PadicInt.toZMod) *ᵥ x) = (D.map PadicInt.toZMod) *ᵥ e x) := by
  sorry

end OMA.S_mo_296469
