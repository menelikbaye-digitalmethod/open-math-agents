import OMAStatements.S_mo_462279
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_462279.main := by
  intro f m hm hf _ _
  have hc : Continuous f := continuousOn_univ.mp ((hf.concaveOn fun _ => by positivity).continuousOn isOpen_univ)
  obtain ⟨y1, -, hy1⟩ := (isCompact_closedBall (0 : ℝ × ℝ) 1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hc.continuousOn
  let M := f y1
  have hM {y : ℝ × ℝ} (hy : ‖y‖ ≤ 1) : f y ≤ M := hy1 (by simpa [Metric.mem_closedBall] using hy)
  have hM0 : f 0 ≤ M := hM (by simp)
  let R0 : ℝ := 2 + 4 * (M - f 0) / m
  have hR0 : 2 ≤ R0 := le_add_of_nonneg_right (div_nonneg (by linarith) hm.le)
  obtain ⟨p, -, hp⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R0).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (by linarith)⟩ hc.continuousOn
  have hp0 : f 0 ≤ f p := hp (Metric.mem_closedBall_self (by linarith))
  have hmax (x : ℝ × ℝ) : f x ≤ f p := by
    by_cases hx : ‖x‖ ≤ R0
    · exact hp (by simpa [Metric.mem_closedBall] using hx)
    · replace hx := lt_of_not_ge hx
      set R := ‖x‖ with hRd
      have hR : 2 < R := hR0.trans_lt hx
      have hb : 0 ≤ 1 / R := by positivity
      have ha : 0 ≤ 1 - 1 / R := sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
      have hs := hf.2 (Set.mem_univ (0 : ℝ × ℝ)) (Set.mem_univ x) ha hb (by ring)
      simp only [smul_zero, zero_add, zero_sub, norm_neg, smul_eq_mul, ← hRd] at hs
      have hu : (1 - 1 / R) * f 0 + 1 / R * f x + m / 2 * (R - 1) ≤ M := by
        have hn : ‖(1 / R) • x‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, ← hRd, one_div_mul_cancel (by linarith)]
        have he : (1 - 1 / R) * (1 / R) * (m / 2 * R ^ 2) = m / 2 * (R - 1) := by field_simp
        linarith [hM hn]
      have hu2 : (R - 1) * f 0 + f x + m / 2 * (R - 1) * R ≤ R * M := by
        have he : R * ((1 - 1 / R) * f 0 + 1 / R * f x + m / 2 * (R - 1)) =
            (R - 1) * f 0 + f x + m / 2 * (R - 1) * R := by field_simp
        nlinarith
      have hgap : 4 * (M - f 0) < (R - 2) * m := (div_lt_iff₀ hm).mp (show 4 * (M - f 0) / m < R - 2 by dsimp [R0] at hx; linarith)
      nlinarith
  exact ⟨p, hmax, fun q hq => (hf.strictConcaveOn hm).eq_of_isMaxOn
    (fun _ _ => hq _) (fun _ _ => hmax _) (Set.mem_univ _) (Set.mem_univ _)⟩
