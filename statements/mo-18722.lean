import Mathlib

/-!
# Linear disjointness of maximal subfields of a central finite-dimensional division algebra

Source: https://mathoverflow.net/questions/18722
Credit: @user (MathOverflow 18722)

Let `D` be a non-commutative division algebra finite-dimensional over its center `Z`,
and let `K` and `L` be maximal subfields of `D` containing `Z`. If `K ∩ L = Z`,
must the multiplication map `g : K ⊗[Z] L →ₗ[Z] D`, `x ⊗ y ↦ x * y`, be injective?
-/

open TensorProduct

namespace OMA.S_mo_18722

noncomputable def mulMap {Z D : Type} [Field Z] [DivisionRing D] [Algebra Z D]
    (K L : Subalgebra Z D) : K ⊗[Z] L →ₗ[Z] D :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun y => (x : D) * (y : D)
          map_add' := fun y1 y2 => by simp [mul_add]
          map_smul' := fun z y => by
            simp only [RingHom.id_apply, SetLike.val_smul, mul_smul_comm] }
      map_add' := fun x1 x2 => by ext y; simp [add_mul]
      map_smul' := fun z x => by
        ext y
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, SetLike.val_smul, smul_mul_assoc] }

theorem main :
    ∀ (D : Type) [DivisionRing D] (Z : Type) [Field Z] [Algebra Z D],
      (∀ x : D, x ∈ Subring.center D → x ∈ (⊥ : Subalgebra Z D)) →
      Module.Finite Z D →
      (∃ a b : D, a * b ≠ b * a) →
      ∀ (K L : Subalgebra Z D),
        IsField K → IsField L →
        (∀ M : Subalgebra Z D, IsField M → K ≤ M → M = K) →
        (∀ M : Subalgebra Z D, IsField M → L ≤ M → M = L) →
        K ⊓ L = ⊥ →
        Function.Injective (mulMap K L) := by
  sorry

end OMA.S_mo_18722
