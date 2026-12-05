import Mathlib

/-!
# Integral closure of the tensor product of rings of integers over a p-adic field

Source: https://mathoverflow.net/questions/469005
Credit: @harryxo

Part (c) asks whether the integral closure of the tensor product of the
rings of integers in the tensor product of the fields is the product of
the rings of integers of the field factors.

Formalization notes:
* The base is the p-adic field from part (b), whose ring of integers is
  `ℤ_[p]`. The ring of integers of a finite extension is the integral
  closure of `ℤ_[p]` in that extension.
* The given decomposition of the generic tensor product is an algebra
  equivalence `e`. The index type is finite, so a product represents
  the source's direct sum of fields.
* The algebra structure used on the generic tensor product is induced
  by the natural map from the tensor product of the rings of integers.
  To be integral over that ring is to be integral over its image.
-/

open scoped TensorProduct

namespace OMA.S_mo_469005

/-- The natural map from the tensor product of the rings of integers to
the tensor product of the fields. -/
noncomputable def integerTensorMap (p : ℕ) [Fact p.Prime]
    (K L : Type) [Field K] [Field L]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
    [Algebra ℤ_[p] K] [Algebra ℤ_[p] L]
    [IsScalarTower ℤ_[p] ℚ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] L] :
    integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L →ₐ[ℤ_[p]]
      K ⊗[ℚ_[p]] L :=
  Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft (R := ℚ_[p]) (S := ℤ_[p])
        (A := K) (B := L)).comp (integralClosure ℤ_[p] K).val)
    (((Algebra.TensorProduct.includeRight (R := ℚ_[p]) (A := K) (B := L)).restrictScalars
        ℤ_[p]).comp (integralClosure ℤ_[p] L).val)
    (fun _ _ => Commute.all _ _)

theorem main : ∀ (p : ℕ) [Fact p.Prime]
    (K L : Type) [Field K] [Field L]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
    [Algebra ℤ_[p] K] [Algebra ℤ_[p] L]
    [IsScalarTower ℤ_[p] ℚ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] L]
    [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] L]
    (ι : Type) [Finite ι] (E : ι → Type) [∀ i, Field (E i)]
    [∀ i, Algebra ℚ_[p] (E i)] [∀ i, Algebra ℤ_[p] (E i)]
    [∀ i, IsScalarTower ℤ_[p] ℚ_[p] (E i)]
    [∀ i, FiniteDimensional ℚ_[p] (E i)]
    (e : K ⊗[ℚ_[p]] L ≃ₐ[ℚ_[p]] (∀ i, E i)),
    letI := (integerTensorMap p K L).toRingHom.toAlgebra
    ∀ z : K ⊗[ℚ_[p]] L,
      IsIntegral (integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L) z ↔
        ∀ i, IsIntegral ℤ_[p] (e z i) := by
  sorry

end OMA.S_mo_469005
