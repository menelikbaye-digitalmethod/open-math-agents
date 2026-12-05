import OMAStatements.S_mo_355622
import Mathlib

private def Wmat : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun i p => if i = p.1 ∧ p.2 = 0 then 1 else 0

private def Hmat : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ :=
  fun p j => if p.1 = j ∧ p.2 = 1 then 1 else 0

private lemma Wmat_mul_transpose : Wmat * Wmat.transpose = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Wmat, Fintype.sum_prod_type]

private lemma Hmat_transpose_mul : Hmat.transpose * Hmat = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Hmat, Fintype.sum_prod_type]

private lemma Wmat_mul_Hmat : Wmat * Hmat = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Wmat, Hmat, Fintype.sum_prod_type]

private lemma rank_one_fin2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 := by
  rw [Matrix.rank_one]
  exact Fintype.card_fin 2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355622.main) := by
  intro h
  have hW_rank : Wmat.rank = 2 := by
    have hle : Wmat.rank ≤ 2 := by
      have := Matrix.rank_le_card_height Wmat
      rwa [Fintype.card_fin] at this
    have hge : 2 ≤ Wmat.rank := by
      calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := rank_one_fin2.symm
        _ = (Wmat * Wmat.transpose).rank := by rw [Wmat_mul_transpose]
        _ ≤ Wmat.rank := Matrix.rank_mul_le_left Wmat Wmat.transpose
    exact le_antisymm hle hge
  have hH_rank : Hmat.rank = min (2 * 2) 2 := by
    have hle : Hmat.rank ≤ 2 := by
      have := Matrix.rank_le_card_width Hmat
      rwa [Fintype.card_fin] at this
    have hge : 2 ≤ Hmat.rank := by
      calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := rank_one_fin2.symm
        _ = (Hmat.transpose * Hmat).rank := by rw [Hmat_transpose_mul]
        _ ≤ Hmat.rank := Matrix.rank_mul_le_right Hmat.transpose Hmat
    have h2 : Hmat.rank = 2 := le_antisymm hle hge
    rw [h2]
    norm_num
  have hW_block : ∀ i j : Fin 2, ∀ u : Fin 2, i ≠ j → Wmat i (j, u) = 0 := by
    intro i j u hij
    simp [Wmat, hij]
  have hlt := h 2 2 2 (by norm_num) (by norm_num) (by norm_num) Hmat hH_rank Wmat hW_rank hW_block
  rw [Wmat_mul_Hmat, Matrix.rank_zero] at hlt
  norm_num at hlt
