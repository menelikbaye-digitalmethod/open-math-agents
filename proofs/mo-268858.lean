import OMAStatements.S_mo_268858

open MeasureTheory Filter Topology OMA.S_mo_268858

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268858.main) := by
  intro h
  have ha : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have limit := h _ ha
  have bound (k : ℕ) : moment k (2 * ((k : ℝ) + 1)) ≤ Real.exp (2 * ((k : ℝ) + 1)) := by
    unfold moment
    calc
      _ ≤ ∫ _ : Sphere k, Real.exp (2 * ((k : ℝ) + 1))
          ∂(uniformSphere k : Measure (Sphere k)) := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
        · exact integrable_const _
        · apply Filter.Eventually.of_forall
          intro x
          apply Real.exp_le_exp.mpr
          have hx : ‖x.val‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using x.property
          have hc := PiLp.norm_apply_le x.val (0 : Fin (k + 1))
          rw [hx, Real.norm_eq_abs] at hc
          nlinarith [mul_nonneg (show 0 ≤ 2 * ((k : ℝ) + 1) by positivity)
            (sub_nonneg.mpr ((le_abs_self _).trans hc))]
      _ = _ := by simp
  have ev := limit.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  obtain ⟨k, hk⟩ := ev.exists
  simp only [Nat.cast_add, Nat.cast_one] at hk
  have hd : (0 : ℝ) < k + 1 := by positivity
  have he : (2 * ((k : ℝ) + 1)) ^ 2 / ((k : ℝ) + 1) = 4 * ((k : ℝ) + 1) := by
    field_simp
    <;> ring
  rw [he, lt_div_iff₀ (Real.exp_pos _)] at hk
  have hex : Real.exp (4 * ((k : ℝ) + 1)) =
      Real.exp (2 * ((k : ℝ) + 1)) * Real.exp (2 * ((k : ℝ) + 1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hex] at hk
  have lower := Real.add_one_le_exp (2 * ((k : ℝ) + 1))
  nlinarith [bound k, Real.exp_pos (2 * ((k : ℝ) + 1)),
    mul_nonneg (show 0 ≤ Real.exp (2 * ((k : ℝ) + 1)) - 2 by linarith)
      (Real.exp_pos (2 * ((k : ℝ) + 1))).le]
