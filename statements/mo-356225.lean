import Mathlib

/-!
# Flat augmentation ideal of a group ring

Source: https://mathoverflow.net/questions/356225
-/

namespace OMA.S_mo_356225

/-- Augmentation homomorphism `ℤ[G] →+* ℤ` sending each group element to `1`. -/
noncomputable def augHom (G : Type) [Group G] : MonoidAlgebra ℤ G →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ G 1).toRingHom

/-- The augmentation ideal `I = ker(ℤ[G] → ℤ)` as a right `ℤ[G]`-submodule of `ℤ[G]`. -/
noncomputable def augIdeal (G : Type) [Group G] :
    Submodule (MonoidAlgebra ℤ G)ᵐᵒᵖ (MonoidAlgebra ℤ G) where
  carrier := {x | augHom G x = 0}
  zero_mem' := map_zero _
  add_mem' {a b} ha hb := by
    change augHom G (a + b) = 0
    change augHom G a = 0 at ha
    change augHom G b = 0 at hb
    rw [map_add, ha, hb, add_zero]
  smul_mem' r x hx := by
    change augHom G (x * r.unop) = 0
    change augHom G x = 0 at hx
    rw [map_mul, hx, zero_mul]

/-- Equational criterion for flatness of a right `R`-module `M`. -/
def IsFlatRightModule (R M : Type) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] : Prop :=
  ∀ (k : ℕ) (m : Fin k → M) (r : Fin k → R),
    (∑ i : Fin k, MulOpposite.op (r i) • m i) = 0 →
      ∃ (n : ℕ) (y : Fin n → M) (a : Fin n → Fin k → R),
        (∀ i : Fin k, m i = ∑ j : Fin n, MulOpposite.op (a j i) • y j) ∧
        (∀ j : Fin n, ∑ i : Fin k, a j i * r i = 0)

theorem main :
    ¬ ∀ (G : Type) [Group G]
        (J : Submodule (MonoidAlgebra ℤ G)ᵐᵒᵖ (MonoidAlgebra ℤ G)),
      IsFlatRightModule (MonoidAlgebra ℤ G) (augIdeal G) →
      (augIdeal G).FG →
      IsFlatRightModule (MonoidAlgebra ℤ G) J →
      J.FG →
      ∃ (L : Submodule (MonoidAlgebra ℤ G)ᵐᵒᵖ (MonoidAlgebra ℤ G)),
        IsFlatRightModule (MonoidAlgebra ℤ G) L ∧
        L.FG ∧
        Nonempty ((↥J × ↥L) ≃ₗ[(MonoidAlgebra ℤ G)ᵐᵒᵖ] ↥(augIdeal G)) := by
  sorry

end OMA.S_mo_356225
