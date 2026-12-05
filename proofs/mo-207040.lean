import OMAStatements.S_mo_207040
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_207040.main := by
  intro n r Q B e A hr
  have diag (x : Fin n → ℂ) : B x x = Q x := QuadraticMap.associated_eq_self_apply ℂ Q x
  have sym (x y : Fin n → ℂ) : B x y = B y x := QuadraticMap.associated_isSymm ℂ Q x y
  have rankA : A.rank = Module.finrank ℂ (LinearMap.range B) := by
    let T := e.dualBasis.equivFun
    have eqL : A.mulVecLin = (T.toLinearMap.comp B).comp e.equivFun.symm.toLinearMap := by
      apply LinearMap.ext
      intro x
      change A.mulVec x = T (B (e.equivFun.symm x))
      have h := LinearMap.toMatrix_mulVec_repr e e.dualBasis B (e.equivFun.symm x)
      change A.mulVec (e.equivFun (e.equivFun.symm x)) = T (B (e.equivFun.symm x)) at h
      rwa [LinearEquiv.apply_symm_apply] at h
    rw [Matrix.rank, eqL,
      LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top.mpr e.equivFun.symm.surjective),
      LinearMap.range_comp]
    exact (T.submoduleMap B.range).symm.finrank_eq
  have expand (x v : Fin n → ℂ) : Q (x + v) = Q x + (B x v + B v x + B v v) := by
    rw [← diag, ← diag]
    simp only [map_add, LinearMap.add_apply]
    ring
  refine ⟨?_, rankA.trans hr, ?_, ?_⟩
  · ext i j
    simpa [A, LinearMap.toMatrix_apply, Matrix.transpose_apply] using sym (e i) (e j)
  · intro v
    constructor
    · intro hv x
      have h : B v = 0 := hv
      rw [expand, sym x v, h]
      simp
    · intro h
      have hz : B v v = 0 := by simpa [diag] using h 0
      apply LinearMap.ext
      intro x
      change B v x = 0
      have he := h x
      rw [expand, sym x v, hz] at he
      linear_combination (1 / 2 : ℂ) * he
  · rw [← hr, LinearMap.finrank_range_add_finrank_ker]
    simp
