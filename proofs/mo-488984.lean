import OMAStatements.S_mo_488984
import Mathlib

open OMA.S_mo_488984

theorem OMA.solution : type_of% @OMA.S_mo_488984.main := by
  intro R _ _ n hn Ω h
  have hs : pairedSum Ω.transpose = (-1 : R)^n * pairedSum Ω := by
    rw [h]
    unfold pairedSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Matrix.neg_apply, ← neg_one_mul (Ω _ _), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  refine ⟨hs, ?_⟩
  unfold rowEuler
  rw [hs]
  have hneg : (-1 : R)^n = algebraMap ℝ R ((-1 : ℝ)^n) := by simp
  rw [hneg, ← Algebra.smul_def, smul_smul]
  congr 1
  rw [neg_mul, inv_neg, ← neg_one_mul ((4 * Real.pi)⁻¹), mul_pow]
  ring
