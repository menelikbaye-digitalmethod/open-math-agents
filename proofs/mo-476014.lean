import OMAStatements.S_mo_476014

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476014.main) := fun h => by
  have hc : ConvexOn ℝ (Set.Ioi 0) fun x => 1 + x + √x :=
    h (1 / 2) (fun x => 1 + x + √x) (fun x => 1 + x) 1 2 (by norm_num) (by norm_num)
      (fun _ _ => by positivity)
      (fun x hx y hy u hu0 hu1 => by
        rw [← Real.sqrt_eq_rpow u, ← Real.sqrt_eq_rpow (1 - u)]
        have := Real.le_sqrt_self_iff.2 hu1.le
        have : 1 - u ≤ √(1 - u) := Real.le_sqrt_self_iff.2 (by linarith)
        have : √(u * x + (1 - u) * y) ≤ √u * √x + √(1 - u) * √y := by
          rw [← Real.sqrt_mul hu0.le, ← Real.sqrt_mul (sub_nonneg.2 hu1.le), Real.sqrt_le_iff]
          exact ⟨by positivity, by nlinarith [Real.sq_sqrt (mul_nonneg hu0.le hx.le), Real.sq_sqrt (mul_nonneg (sub_nonneg.2 hu1.le) hy.le), mul_nonneg (Real.sqrt_nonneg (u * x)) (Real.sqrt_nonneg ((1 - u) * y))]⟩
        nlinarith)
      (fun _ hx => by linarith)
      ⟨convex_Ioi 0, fun _ _ _ _ _ _ _ _ hab => by dsimp; nlinarith⟩
      (by norm_num) (by norm_num) (fun x hx => ⟨by nlinarith [Real.sqrt_nonneg x], by nlinarith [Real.sq_sqrt hx.le]⟩)
  have hi := hc.2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (9 : ℝ) ∈ Set.Ioi 0) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num [show √(9 : ℝ) = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; simp] at hi
  linarith [Real.lt_sqrt_of_sq_lt (show (2 : ℝ) ^ 2 < 5 by norm_num)]
