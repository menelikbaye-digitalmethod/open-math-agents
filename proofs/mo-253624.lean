import OMAStatements.S_mo_253624
import Mathlib

open OMA.S_mo_253624

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253624.main) := by
  intro h
  let A : Matrix (Fin 2) (Fin 2) ℤ := ![![2, 0], ![0, 2]]
  let B : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 1], ![0, 4]]
  have hg : Nat.gcd 2 A.det.natAbs = Nat.gcd 2 B.det.natAbs := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    norm_num [A, B]
  have heq := h 2 2 2 (by norm_num) (by norm_num) A B hg
  simp only [weightedSum] at heq
  simp_rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type] at heq
  norm_num [ramanujan, A, B, finTwoArrowEquiv_symm_apply, Fin.sum_univ_two,
    Fin.prod_univ_two, ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 2),
    ArithmeticFunction.moebius_apply_one] at heq

