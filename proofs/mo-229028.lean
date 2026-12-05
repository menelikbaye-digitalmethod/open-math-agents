import OMAStatements.S_mo_229028

open Polynomial

-- The coefficients of 1 + X³ satisfy the stated adjacent inequalities.
-- At 0 and 1, the geometric mean is √2, which exceeds the value 9/8 at 1/2.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229028.main) := by
  intro h
  let p : ℝ[X] := 1 + X ^ 3
  have c (k : ℕ) : p.coeff k = if k = 0 ∨ k = 3 then 1 else 0 := by
    simp only [p, coeff_add, coeff_one, coeff_X_pow]
    split_ifs <;> first | omega | norm_num
  have b := h p (fun k => by rw [c]; split <;> norm_num)
    (fun k hk => by simp only [c]; split_ifs <;> simp_all)
    0 1 le_rfl (by norm_num) (1 / 2) (by norm_num) (by norm_num)
  norm_num [p] at b
  rw [← Real.sqrt_eq_rpow] at b
  exact (not_le_of_gt ((Real.lt_sqrt (by norm_num)).2 (by norm_num))) b
