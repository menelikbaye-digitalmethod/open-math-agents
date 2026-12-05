import OMAStatements.S_mo_470654

namespace OMA.X_mo_470654

open Matrix

lemma unit_pencil {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (hM : M.IsHermitian)
    (z : ℂ) (hz : z.im ≠ 0) : IsUnit (Matrix.scalar n z - M) := by
  rw [isUnit_iff_isUnit_det, ← eval_charpoly, hM.charpoly_eq, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _ h
  apply hz
  have := congrArg Complex.im h
  simpa using this

lemma blk {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (K : Matrix n n ℂ)
    (hK : IsUnit K) (hP : IsUnit (fromBlocks A B C K)) :
    IsUnit (A - B * K⁻¹ * C) ∧ (fromBlocks A B C K).det = K.det * (A - B * K⁻¹ * C).det ∧
      (fromBlocks A B C K)⁻¹ = fromBlocks (A - B * K⁻¹ * C)⁻¹ (-((A - B * K⁻¹ * C)⁻¹ * B * K⁻¹))
        (-(K⁻¹ * C * (A - B * K⁻¹ * C)⁻¹))
        (K⁻¹ + K⁻¹ * C * (A - B * K⁻¹ * C)⁻¹ * B * K⁻¹) := by
  letI := hK.invertible
  have hdet : (fromBlocks A B C K).det = K.det * (A - B * K⁻¹ * C).det := by
    rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv]
  have hS : IsUnit (A - B * K⁻¹ * C) := by
    rw [isUnit_iff_isUnit_det]
    rw [isUnit_iff_isUnit_det, hdet] at hP
    exact isUnit_of_mul_isUnit_right hP
  refine ⟨hS, hdet, ?_⟩
  letI : Invertible (A - B * ⅟K * C) := by rw [invOf_eq_nonsing_inv]; exact hS.invertible
  letI := hP.invertible
  have key := invOf_fromBlocks₂₂_eq A B C K
  simp only [invOf_eq_nonsing_inv] at key
  exact key

end OMA.X_mo_470654

open Matrix OMA.X_mo_470654 in
theorem OMA.solution : type_of% @OMA.S_mo_470654.main := by
  intro I _ _ D H E hD hH z hz
  have hK : IsUnit (OMA.S_mo_470654.pencil z D) := unit_pencil D hD z hz
  have hPH : (fromBlocks H E Eᴴ D).IsHermitian := hH.fromBlocks rfl hD
  have hPe : fromBlocks (OMA.S_mo_470654.pencil z H) (-E) (-Eᴴ) (OMA.S_mo_470654.pencil z D) =
      Matrix.scalar (Fin 2 ⊕ I) z - fromBlocks H E Eᴴ D := by
    ext (i | i) (j | j) <;>
      simp [OMA.S_mo_470654.pencil, Matrix.sub_apply, Matrix.diagonal_apply]
  have hP : IsUnit (fromBlocks (OMA.S_mo_470654.pencil z H) (-E) (-Eᴴ)
      (OMA.S_mo_470654.pencil z D)) := by
    rw [hPe]; exact unit_pencil _ hPH z hz
  obtain ⟨h1, h2, h3⟩ := blk _ _ _ _ hK hP
  exact ⟨hK, h1, h2, h3⟩
