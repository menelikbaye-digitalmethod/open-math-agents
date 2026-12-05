import OMAStatements.S_mo_342002

theorem OMA.solution : type_of% @OMA.S_mo_342002.main := by
  constructor
  · intro n p _ f hf x y z
    have hc : IsCompact (segment ℝ y x) := by
      rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
    obtain ⟨C, hC⟩ := (hc.image (hf.continuous_fderiv (by norm_num)).norm).bddAbove
    have hb : ∀ w ∈ segment ℝ y x, ‖fderiv ℝ f w‖ ≤ C := fun w hw => hC ⟨w, hw, rfl⟩
    have hd := (convex_segment (𝕜 := ℝ) y x).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hf.differentiable (by norm_num) w) hb (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
    refine ⟨C, hb, ?_⟩
    calc
      _ ≤ ‖f x - f y‖ * ‖fderiv ℝ f z (x - y)‖ := abs_real_inner_le_norm _ _
      _ ≤ (C * ‖x - y‖) * (‖fderiv ℝ f z‖ * ‖x - y‖) :=
        mul_le_mul hd ((fderiv ℝ f z).le_opNorm _) (norm_nonneg _) (le_trans (norm_nonneg _) hd)
      _ = _ := by ring
  · have hd : deriv (fun t : ℝ => t ^ 2) (1 / 2) = 1 := by norm_num [deriv_pow_field]
    refine ⟨fun t : ℝ => t ^ 2, contDiff_id.pow 2, hd, fun r => ⟨(r + 1) / 2, (r - 1) / 2, by ring, ?_⟩⟩
    rw [hd]
    ring
