import FormalConjectures.WrittenOnTheWallII.Test

-- Shortened from the merged proof and the pending shorter proof in PR 107476.

open SimpleGraph Matrix Polynomial WrittenOnTheWallII.Test

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.Star5_cvetkovic := by
  let A : Matrix (Fin 1 ⊕ Fin 5) (Fin 2) ℝ := fun i j => if i.isLeft = (j == 0) then 1 else 0
  let B : Matrix (Fin 2) (Fin 1 ⊕ Fin 5) ℝ := fun i j => if j.isRight = (i == 0) then 1 else 0
  have hA : Star5.adjMatrix ℝ = A * B := by
    ext i j
    rw [adjMatrix_apply, mul_apply]
    cases i <;> cases j <;> norm_num [Star5, completeBipartiteGraph_adj, Fin.sum_univ_two, A, B]
  have hB : B * A = !![0,5;1,0] := by
    ext i j
    rw [mul_apply, Fintype.sum_sum_type]
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ, A, B]
  have hpoly : (Star5.adjMatrix ℝ).charpoly = X^4 * (X^2 - C 5) := by
    rw [hA, charpoly_mul_comm_of_le _ _ (by decide), hB]
    norm_num [charpoly, charmatrix, det_fin_two, one_apply]
    ring
  have hf : X^2 - C 5 = (X - C √5) * (X + C √5) := by
    nth_rw 1 [← Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    rw [map_pow]
    ring
  have h : 0 < √5 := by positivity
  simp [cvetkovic, hpoly, hf, roots_mul, X_sub_C_ne_zero, X_add_C_ne_zero, h.ne, h.ne', h.asymm,
    Multiset.countP_eq_card_filter, Multiset.filter_nsmul, Multiset.filter_singleton]
