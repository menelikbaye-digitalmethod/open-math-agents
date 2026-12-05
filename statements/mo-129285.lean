import Mathlib

/-!
# universal enveloping algebras and commutator subalgebras
[Source](https://mathoverflow.net/questions/129285)
-/

open scoped TensorProduct

namespace OMA.S_mo_129285

/-- The canonical comultiplication `Δ : U(L) →ₐ[k] U(L) ⊗[k] U(L)` sending `ι x ↦ ι x ⊗ 1 + 1 ⊗ ι x`. -/
noncomputable def comul (k L : Type*) [CommRing k] [LieRing L] [LieAlgebra k L] :
    UniversalEnvelopingAlgebra k L →ₐ[k]
      UniversalEnvelopingAlgebra k L ⊗[k] UniversalEnvelopingAlgebra k L :=
  letI : LieRing (UniversalEnvelopingAlgebra k L ⊗[k] UniversalEnvelopingAlgebra k L) :=
    LieRing.ofAssociativeRing
  letI : LieAlgebra k (UniversalEnvelopingAlgebra k L ⊗[k] UniversalEnvelopingAlgebra k L) :=
    LieAlgebra.ofAssociativeAlgebra
  letI : LieRing (UniversalEnvelopingAlgebra k L) := LieRing.ofAssociativeRing
  letI : LieAlgebra k (UniversalEnvelopingAlgebra k L) := LieAlgebra.ofAssociativeAlgebra
  UniversalEnvelopingAlgebra.lift k
    { toFun := fun x =>
        UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k x
      map_add' := fun x y => by
        simp [TensorProduct.add_tmul, TensorProduct.tmul_add]
        abel
      map_smul' := fun r x => by
        simp [TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      map_lie' := fun {x y} => by
        change UniversalEnvelopingAlgebra.ι k ⁅x, y⁆ ⊗ₜ[k] 1 +
            1 ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k ⁅x, y⁆ =
          (UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k x) *
            (UniversalEnvelopingAlgebra.ι k y ⊗ₜ[k] 1 + 1 ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k y) -
          (UniversalEnvelopingAlgebra.ι k y ⊗ₜ[k] 1 + 1 ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k y) *
            (UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k x)
        have hxy : UniversalEnvelopingAlgebra.ι k ⁅x, y⁆ =
            UniversalEnvelopingAlgebra.ι k x * UniversalEnvelopingAlgebra.ι k y -
            UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k x :=
          (UniversalEnvelopingAlgebra.ι k).map_lie x y
        rw [hxy, mul_add, add_mul, add_mul, mul_add, add_mul, add_mul]
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
          TensorProduct.sub_tmul, TensorProduct.tmul_sub]
        abel }

/-- The antipode of `U(L)` as an algebra homomorphism `U(L) →ₐ[k] U(L)ᵐᵒᵖ`, sending `ι x ↦ op (-ι x)`. -/
noncomputable def antipodeAlgHomOp (k L : Type*) [CommRing k] [LieRing L] [LieAlgebra k L] :
    UniversalEnvelopingAlgebra k L →ₐ[k] (UniversalEnvelopingAlgebra k L)ᵐᵒᵖ :=
  letI : LieRing (UniversalEnvelopingAlgebra k L)ᵐᵒᵖ := LieRing.ofAssociativeRing
  letI : LieAlgebra k (UniversalEnvelopingAlgebra k L)ᵐᵒᵖ := LieAlgebra.ofAssociativeAlgebra
  letI : LieRing (UniversalEnvelopingAlgebra k L) := LieRing.ofAssociativeRing
  letI : LieAlgebra k (UniversalEnvelopingAlgebra k L) := LieAlgebra.ofAssociativeAlgebra
  UniversalEnvelopingAlgebra.lift k
    { toFun := fun x => MulOpposite.op (-UniversalEnvelopingAlgebra.ι k x)
      map_add' := fun x y => by simp [add_comm]
      map_smul' := fun r x => by simp
      map_lie' := fun {x y} => by
        change MulOpposite.op (-UniversalEnvelopingAlgebra.ι k ⁅x, y⁆) =
          MulOpposite.op (-UniversalEnvelopingAlgebra.ι k x) *
            MulOpposite.op (-UniversalEnvelopingAlgebra.ι k y) -
          MulOpposite.op (-UniversalEnvelopingAlgebra.ι k y) *
            MulOpposite.op (-UniversalEnvelopingAlgebra.ι k x)
        have hxy : UniversalEnvelopingAlgebra.ι k ⁅x, y⁆ =
            UniversalEnvelopingAlgebra.ι k x * UniversalEnvelopingAlgebra.ι k y -
            UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k x :=
          (UniversalEnvelopingAlgebra.ι k).map_lie x y
        rw [hxy]
        simp [← MulOpposite.op_mul, ← MulOpposite.op_sub] }

/-- The antipode `S : U(L) →ₗ[k] U(L)` of the Hopf algebra `U(L)`. -/
noncomputable def antipode (k L : Type*) [CommRing k] [LieRing L] [LieAlgebra k L] :
    UniversalEnvelopingAlgebra k L →ₗ[k] UniversalEnvelopingAlgebra k L :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap.comp (antipodeAlgHomOp k L).toLinearMap

/-- Bilinear extension of `(a₁ ⊗ a₂, b₁ ⊗ b₂) ↦ a₁ * b₁ * S(a₂) * S(b₂)`. -/
noncomputable def hopfCommTensor (k L : Type*) [CommRing k] [LieRing L] [LieAlgebra k L] :
    (UniversalEnvelopingAlgebra k L ⊗[k] UniversalEnvelopingAlgebra k L) →ₗ[k]
      (UniversalEnvelopingAlgebra k L ⊗[k] UniversalEnvelopingAlgebra k L) →ₗ[k]
        UniversalEnvelopingAlgebra k L :=
  TensorProduct.lift
    { toFun := fun a₁ =>
        { toFun := fun a₂ =>
            TensorProduct.lift
              { toFun := fun b₁ =>
                  { toFun := fun b₂ =>
                      a₁ * b₁ * antipode k L a₂ * antipode k L b₂
                    map_add' := fun b₂ b₂' => by simp [mul_add]
                    map_smul' := fun r b₂ => by simp }
                map_add' := fun b₁ b₁' => by
                  ext b₂
                  simp [mul_add, add_mul]
                map_smul' := fun r b₁ => by
                  ext b₂
                  simp }
          map_add' := fun a₂ a₂' => by
            ext b₁ b₂
            simp [mul_add, add_mul]
          map_smul' := fun r a₂ => by
            ext b₁ b₂
            simp }
      map_add' := fun a₁ a₁' => by
        ext a₂ b₁ b₂
        simp [add_mul]
      map_smul' := fun r a₁ => by
        ext a₂ b₁ b₂
        simp }

/-- The Hopf commutator `∑ a₁ b₁ S(a₂) S(b₂)` in `U(L)`. -/
noncomputable def hopfComm (k L : Type*) [CommRing k] [LieRing L] [LieAlgebra k L]
    (a b : UniversalEnvelopingAlgebra k L) : UniversalEnvelopingAlgebra k L :=
  hopfCommTensor k L (comul k L a) (comul k L b)

/-- The canonical image of `U(A)` as a subalgebra of `U(L)`. -/
noncomputable def ueaSubalg (k : Type*) {L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    (A : LieSubalgebra k L) : Subalgebra k (UniversalEnvelopingAlgebra k L) :=
  letI : LieRing (UniversalEnvelopingAlgebra k L) := LieRing.ofAssociativeRing
  letI : LieAlgebra k (UniversalEnvelopingAlgebra k L) := LieAlgebra.ofAssociativeAlgebra
  (UniversalEnvelopingAlgebra.lift k ((UniversalEnvelopingAlgebra.ι k).comp A.incl)).range

/-- The Lie subalgebra `[A, B]` generated by `{[a, b] : a ∈ A, b ∈ B}`. -/
def lieComm (k : Type*) {L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    (A B : LieSubalgebra k L) : LieSubalgebra k L :=
  LieSubalgebra.lieSpan k L { x : L | ∃ a ∈ A, ∃ b ∈ B, x = ⁅a, b⁆ }

/-- A subalgebra of `U(L)` is a Hopf subalgebra if it is closed under `Δ` and `S`. -/
def IsHopfSubalgebra (k : Type*) {L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    (K : Subalgebra k (UniversalEnvelopingAlgebra k L)) : Prop :=
  (∀ x ∈ K, comul k L x ∈ (Algebra.TensorProduct.map K.val K.val).range) ∧
  (∀ x ∈ K, antipode k L x ∈ K)

/-- The Hopf subalgebra of `U(L)` generated by a subset `S ⊆ U(L)`. -/
noncomputable def hopfSubalgebraGenerated (k : Type*) {L : Type*} [CommRing k] [LieRing L]
    [LieAlgebra k L] (S : Set (UniversalEnvelopingAlgebra k L)) :
    Subalgebra k (UniversalEnvelopingAlgebra k L) :=
  sInf { K : Subalgebra k (UniversalEnvelopingAlgebra k L) | IsHopfSubalgebra k K ∧ S ⊆ K }

theorem main :
    ∀ (k : Type) [Field k] [CharZero k] (L : Type) [LieRing L] [LieAlgebra k L]
      (A B : LieSubalgebra k L),
      ueaSubalg k (lieComm k A B) =
        hopfSubalgebraGenerated k
          { x | ∃ a ∈ ueaSubalg k A, ∃ b ∈ ueaSubalg k B, x = hopfComm k L a b } := by
  sorry

end OMA.S_mo_129285
