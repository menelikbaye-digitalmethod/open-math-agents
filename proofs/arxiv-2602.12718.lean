import OMAStatements.S_arxiv_2602_12718
import Mathlib

open scoped TensorProduct

namespace X12718

theorem prim_zero {R D : Type*} [CommRing R] [CommGroup D] (y : MonoidAlgebra R D)
    (h : Coalgebra.comul (R := R) y = y ⊗ₜ[R] 1 + 1 ⊗ₜ[R] y) : y = 0 := by
  classical
  let c : D → MonoidAlgebra R D →ₗ[R] R := fun d =>
    Finsupp.lapply d ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
  have hc : ∀ d z, c d z = z.coeff d := fun d z => rfl
  let φ : D → MonoidAlgebra R D ⊗[R] MonoidAlgebra R D →ₗ[R] R := fun d =>
    TensorProduct.lift ((LinearMap.mul R R).compl₁₂ (c d) (c d))
  have key : ∀ d (z : MonoidAlgebra R D), φ d (Coalgebra.comul (R := R) z) = z.coeff d := by
    intro d z
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]; rfl
    | single e r =>
      rw [MonoidAlgebra.comul_single]
      simp [φ, hc, Finsupp.single_apply]
      by_cases he : e = d <;> simp [he]
  have hy : ∀ d, y.coeff d = 0 := by
    intro d
    have := congrArg (φ d) h
    rw [key] at this
    simp [φ, hc, MonoidAlgebra.one_def, Finsupp.single_apply] at this
    split_ifs at this with hd
    · linear_combination -this
    · simpa using this
  ext d
  simpa using hy d
end X12718

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_12718.main := by
  intro k R D V _ _ _ _ _ _ _ _ f
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply]
  show _ = (Algebra.ofId R (MonoidAlgebra R D))
    (SymmetricAlgebra.algebraMapInv (SymmetricAlgebra.ι R (R ⊗[k] V) x))
  rw [SymmetricAlgebra.algebraMapInv_ι, map_zero]
  apply X12718.prim_zero
  have h1 := CoalgHomClass.map_comp_comul_apply f (SymmetricAlgebra.ι R (R ⊗[k] V) x)
  rw [SymmetricAlgebra.comul_ι] at h1
  show Coalgebra.comul (R := R) (f (SymmetricAlgebra.ι R (R ⊗[k] V) x)) =
    f (SymmetricAlgebra.ι R (R ⊗[k] V) x) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] f (SymmetricAlgebra.ι R (R ⊗[k] V) x)
  rw [← h1]
  simp
