import OMAStatements.S_mo_442730

-- Proof of mo-442730: X A Xᵀ = B has exactly one positive semidefinite solution,
-- X = A^(-1/2) (A^(1/2) B A^(1/2))^(1/2) A^(-1/2).
-- Credit: @t1c1
-- Author: Thomas Ciszek
-- With S = A^(1/2) (invertible since A is) and R = (S B S)^(1/2), the matrix S⁻¹ R S⁻¹ is positive
-- semidefinite by congruence and solves the equation. For any solution X, S X S is positive
-- semidefinite and squares to S (X A X) S = S B S, so S X S = R by uniqueness of the positive
-- semidefinite square root, and X = S⁻¹ R S⁻¹.

open scoped MatrixOrder
open Matrix

variable {n : ℕ}

private theorem transpose_of_psd {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) : Xᵀ = X := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hX.isHermitian

private theorem psd_sqrt (A : Matrix (Fin n) (Fin n) ℝ) : (CFC.sqrt A).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)

private theorem congr_psd {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.PosSemidef) (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : Sᵀ = S) : (S * Y * S).PosSemidef := by
  have := hY.mul_mul_conjTranspose_same S
  rwa [conjTranspose_eq_transpose_of_trivial, hS] at this

theorem OMA.solution : type_of% @OMA.S_mo_442730.main := by
  intro n A B hA hAd hB _
  set S := CFC.sqrt A with hSdef
  have hSp : S.PosSemidef := psd_sqrt A
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hSt : Sᵀ = S := transpose_of_psd hSp
  have hSu : IsUnit S.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    apply hAd
    rw [← hSS, det_mul, h0, zero_mul]
  have hSit : (S⁻¹)ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hSt]
  set M := S * B * S with hMdef
  have hMp : M.PosSemidef := congr_psd hB S hSt
  set R := CFC.sqrt M with hRdef
  have hRp : R.PosSemidef := psd_sqrt M
  have hRR : R * R = M := CFC.sqrt_mul_sqrt_self M hMp.nonneg
  have hRt : Rᵀ = R := transpose_of_psd hRp
  refine ⟨S⁻¹ * R * S⁻¹, ⟨congr_psd hRp S⁻¹ hSit, ?_⟩, ?_⟩
  · rw [transpose_mul, transpose_mul, hSit, hRt, ← hSS]
    simp only [Matrix.mul_assoc]
    rw [nonsing_inv_mul_cancel_left (A := S) (h := hSu), mul_nonsing_inv_cancel_left (A := S) (h := hSu),
      ← Matrix.mul_assoc R R, hRR, hMdef]
    simp only [Matrix.mul_assoc]
    rw [nonsing_inv_mul_cancel_left (A := S) (h := hSu), mul_nonsing_inv (A := S) (h := hSu), Matrix.mul_one]
  · rintro X ⟨hXp, hXe⟩
    have hXt : Xᵀ = X := transpose_of_psd hXp
    rw [hXt] at hXe
    have hYp : (S * X * S).PosSemidef := congr_psd hXp S hSt
    have hYY : (S * X * S) * (S * X * S) = M := by
      rw [hMdef, ← hXe, ← hSS]
      simp only [Matrix.mul_assoc]
    have hY : S * X * S = R := (CFC.sqrt_unique hYY hYp.nonneg).symm
    calc X = S⁻¹ * (S * X * S) * S⁻¹ := by
          simp only [Matrix.mul_assoc]
          rw [nonsing_inv_mul_cancel_left (A := S) (h := hSu), mul_nonsing_inv (A := S) (h := hSu), Matrix.mul_one]
      _ = S⁻¹ * R * S⁻¹ := by rw [hY]
