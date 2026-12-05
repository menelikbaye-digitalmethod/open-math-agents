import OMAStatements.S_mo_496654

open OMA.S_mo_496654 Polynomial
open scoped Matrix BigOperators

private theorem walk_cycle (A : Adj) (hn : ∀ i j, 0 ≤ A i j)
    (h02 : 1 ≤ A 0 2) (h20 : 1 ≤ A 2 0) : hasWalks A := by
  have hnPow (k : ℕ) : ∀ i j, 0 ≤ (A^k) i j := by
    induction k with
    | zero => intro i j; simp [Matrix.one_apply]; split <;> norm_num
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hn l j)
  have he (k : ℕ) : 1 ≤ (A^k) 0 0 ∨ 1 ≤ (A^k) 0 2 := by
    induction k with
    | zero => exact Or.inl (by simp)
    | succ k ih =>
      rcases ih with h | h
      · right
        rw [pow_succ, Matrix.mul_apply]
        exact (one_le_mul_of_one_le_of_one_le h h02).trans
          (Finset.single_le_sum (fun j _ => mul_nonneg (hnPow k 0 j) (hn j 2)) (Finset.mem_univ 0))
      · left
        rw [pow_succ, Matrix.mul_apply]
        exact (one_le_mul_of_one_le_of_one_le h h20).trans
          (Finset.single_le_sum (fun j _ => mul_nonneg (hnPow k 0 j) (hn j 0)) (Finset.mem_univ 2))
  intro k
  rcases he k with h | h
  · exact ⟨0, 0, zero_lt_one.trans_le h⟩
  · exact ⟨0, 2, zero_lt_one.trans_le h⟩

private theorem poly_complete :
    complete.charpoly = (X - 4) * (X + 1)^4 := by
  have hc : complete.charmatrix =
      !![X,-1,-1,-1,-1; -1,X,-1,-1,-1; -1,-1,X,-1,-1; -1,-1,-1,X,-1; -1,-1,-1,-1,X] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.charmatrix_apply, complete]
  rw [Matrix.charpoly, hc]
  eval_det
  ring

private theorem poly_bipartite :
    bipartite.charpoly = (X^2 - 6) * X^3 := by
  have hc : bipartite.charmatrix =
      !![X,0,-1,-1,-1; 0,X,-1,-1,-1; -1,-1,X,0,0; -1,-1,0,X,0; -1,-1,0,0,X] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.charmatrix_apply, bipartite]
  rw [Matrix.charpoly, hc]
  eval_det
  ring

private theorem poly_star :
    OMA.S_mo_496654.star.charpoly = (X^2 - 3) * X^3 := by
  have hc : OMA.S_mo_496654.star.charmatrix =
      !![X,0,-1,-1,-1; 0,X,0,0,0; -1,0,X,0,0; -1,0,0,X,0; -1,0,0,0,X] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.charmatrix_apply, OMA.S_mo_496654.star]
  rw [Matrix.charpoly, hc]
  eval_det
  ring

theorem OMA.solution : type_of% @OMA.S_mo_496654.main := by
  have hn (i j : Fin 5) : 0 ≤ OMA.S_mo_496654.star i j ∧
      OMA.S_mo_496654.star i j ≤ bipartite i j ∧ bipartite i j ≤ complete i j := by
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨hn, poly_complete, poly_bipartite, poly_star, by simp,
    walk_cycle complete (fun i j => (hn i j).1.trans ((hn i j).2.1.trans (hn i j).2.2))
      (by decide) (by decide),
    walk_cycle bipartite (fun i j => (hn i j).1.trans (hn i j).2.1) (by decide) (by decide),
    walk_cycle OMA.S_mo_496654.star (fun i j => (hn i j).1) (by decide) (by decide), ?_⟩
  intro n
  have ht : (directedPath n).IsUpperTriangular := by
    intro i j hij
    change (if i.val + 1 = j.val then (1 : ℤ) else 0) = 0
    have hh : j.val < i.val := hij
    rw [if_neg (by omega)]
  refine ⟨?_, ?_⟩
  · rw [Matrix.charpoly_of_isUpperTriangular _ ht]
    have hd (i : Fin (n+1)) : directedPath n i i = 0 := by
      simp [directedPath, Matrix.of_apply]
    simp [hd]
  · intro i
    simp [directedPath, Matrix.of_apply]
