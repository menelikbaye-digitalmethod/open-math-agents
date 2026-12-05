import OMAStatements.S_mo_423353
import Mathlib

-- Problem: A gsvd variation: Two SVDs with common matrix (MathOverflow 423353)
-- Credit: @yhay81
--
-- If A = U D X^* with U unitary and D diagonal, then A^* A = X (D^* D) X^*. With a common
-- unitary X, the matrices A₁^* A₁ and A₂^* A₂ are both conjugated to diagonal matrices by X,
-- so they commute. For the example A₁^* A₁ = A₁ and A₂^* A₂ = A₂, but the (0, 1) entries
-- of A₁ A₂ and A₂ A₁ are 0 and -1/2.

namespace OMA.P423353

open Matrix

theorem gram (U X : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1) (a : Fin 2 → ℂ) :
    (U * diagonal a * Xᴴ)ᴴ * (U * diagonal a * Xᴴ) =
      X * diagonal (fun i => star (a i) * a i) * Xᴴ := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose]
  calc X * ((diagonal (star a)) * Uᴴ) * (U * diagonal a * Xᴴ)
      = X * (diagonal (star a) * (Uᴴ * U) * diagonal a) * Xᴴ := by
        simp only [Matrix.mul_assoc]
    _ = X * diagonal (fun i => star (a i) * a i) * Xᴴ := by
        rw [hU, Matrix.mul_one, diagonal_mul_diagonal]
        rfl

theorem diag_comm (f g : Fin 2 → ℂ) : diagonal f * diagonal g = diagonal g * diagonal f := by
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  ring

theorem main_true : type_of% @OMA.S_mo_423353.main := by
  rintro ⟨U₁, hU₁, U₂, hU₂, X, hX, d₁, d₂, h₁, h₂⟩
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU₁ hU₂ hX
  have e₁ := gram U₁ X hU₁ (fun i => (d₁ i : ℂ))
  have e₂ := gram U₂ X hU₂ (fun i => (d₂ i : ℂ))
  rw [← h₁] at e₁
  rw [← h₂] at e₂
  set A₁ : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 0; 0, 1] with hA₁
  set A₂ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), -1 / 2; -1 / 2, 1 / 2] with hA₂
  have hc : A₁ᴴ * A₁ * (A₂ᴴ * A₂) = A₂ᴴ * A₂ * (A₁ᴴ * A₁) := by
    rw [e₁, e₂]
    set D₁ := diagonal (fun i => star ((d₁ i : ℂ)) * (d₁ i : ℂ))
    set D₂ := diagonal (fun i => star ((d₂ i : ℂ)) * (d₂ i : ℂ))
    calc X * D₁ * Xᴴ * (X * D₂ * Xᴴ) = X * (D₁ * (Xᴴ * X) * D₂) * Xᴴ := by
          simp only [Matrix.mul_assoc]
      _ = X * (D₂ * (Xᴴ * X) * D₁) * Xᴴ := by
          rw [hX, Matrix.mul_one, Matrix.mul_one, diag_comm]
      _ = X * D₂ * Xᴴ * (X * D₁ * Xᴴ) := by
          simp only [Matrix.mul_assoc]
  have h01 := congrFun (congrFun hc 0) 1
  rw [hA₁, hA₂] at h01
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, map_ofNat] at h01
  norm_num at h01

end OMA.P423353

theorem OMA.solution : type_of% @OMA.S_mo_423353.main := OMA.P423353.main_true
