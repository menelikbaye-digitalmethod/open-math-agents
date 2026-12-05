import OMAStatements.S_mo_226852
import Mathlib

open OMA.S_mo_226852 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_226852.main := by
  intro n x hx k
  have hP : ∏ j, (X - C (x j)) = (X - C (x k)) * ∏ j ∈ Finset.univ.erase k, (X - C (x j)) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
  rw [hP]
  set s := Finset.univ.erase k with hs
  set Q := ∏ j ∈ s, (X - C (x j)) with hQ
  have hQ' : (derivative Q).eval (x k) = ∑ j ∈ s, Q.eval (x k) * (1 / (x k - x j)) := by
    rw [hQ, Polynomial.derivative_prod_finset]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_finset_sum,
      eval_prod, eval_sub, eval_X, eval_C]
    apply Finset.sum_congr rfl
    intro j hj
    have hne : x k - x j ≠ 0 := sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hj) (hx h).symm)
    rw [← Finset.prod_erase_mul _ _ hj]
    field_simp
  simp only [derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    zero_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, zero_add]
  rw [hQ', Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring
