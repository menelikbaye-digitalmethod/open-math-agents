import OMAStatements.S_mo_373897
import Mathlib

open OMA.S_mo_373897

theorem OMA.solution : type_of% @OMA.S_mo_373897.main := by
  intro H gamma k m r G A B hr hf bG bA bB
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr hf
  intro z hz
  rw [coefficient, norm_mul]
  apply mul_le_mul (bG z hz) _ (norm_nonneg _) ((norm_nonneg _).trans (bG z hz))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro n hn
  have hn' : n ≤ k := by simpa using Finset.mem_range.mp hn
  simp only [norm_div, norm_mul, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul (bA z hz n hn') (bB z hz (k - n) (Nat.sub_le _ _))
    (norm_nonneg _) ((norm_nonneg _).trans (bA z hz n hn'))
