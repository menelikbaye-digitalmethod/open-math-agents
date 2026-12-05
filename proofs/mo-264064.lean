import OMAStatements.S_mo_264064
import Mathlib
open scoped TensorProduct
open LaurentPolynomial
theorem OMA.solution : type_of% @OMA.S_mo_264064.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ e
    exact ⟨LaurentPolynomial.eval₂ (Int.castRingHom K) e, by simp⟩
  · intro e
    let f := LaurentPolynomial.eval₂ (algebraMap ℚ ℂ) e
    refine ⟨f.toRatAlgHom, ?_⟩
    change f (T 1) = _
    simp [f]
  · intro K _ p _ hp
    constructor
    intro f
    have h : f (p : ℚ) = f 0 := by simp
    exact hp (by exact_mod_cast f.injective h)
  · intro R S _ _ _ _ _ _ U _ _
    exact ⟨(Algebra.TensorProduct.assoc R S ℂ ℂ S U).symm.trans
      (Algebra.TensorProduct.congr (Algebra.TensorProduct.rid S ℂ ℂ)
        (AlgEquiv.refl : U ≃ₐ[R] U))⟩
  · intro R _ _ U _ _ q e he
    rw [← he, ← IsScalarTower.algebraMap_apply R ℂ]
