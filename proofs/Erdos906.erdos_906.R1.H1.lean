import OMAReductions.R_Erdos906_erdos_906_R1

/-!
Proves density of `{z : ℂ | ∃ k, iteratedDeriv (n k) f z = 0}` for every strictly increasing
sequence `n : ℕ → ℕ` from the cofinite Gaussian-rational disk zero property: approximates any
`w : ℂ` within `ε / 2` by a Gaussian rational `a + b * I`, picks `1 / m < ε / 2`, and uses
`N₀ ≤ n N₀` (`StrictMono.id_le`) to find a zero of `iteratedDeriv (n N₀) f` inside `B(w, ε)`.
-/

theorem OMA.solution : OMA.R_Erdos906_erdos_906_R1.H1 := by
  rintro ⟨f, htrans, hdiff, hzeros⟩
  refine ⟨f, htrans, hdiff, fun n hn => ?_⟩
  rw [Metric.dense_iff]
  intro w ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < (m : ℝ) := lt_trans (div_pos two_pos hε) hm
    have : 0 < m := by exact_mod_cast this
    omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h1m : 1 / (m : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hm_pos]
    have h1 := (div_lt_iff₀ hε).mp hm
    linarith
  have hqa : ∃ a : ℚ, |w.re - (a : ℝ)| < ε / 4 := by
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show w.re - ε / 4 < w.re + ε / 4 by linarith)
    exact ⟨a, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hqb : ∃ b : ℚ, |w.im - (b : ℝ)| < ε / 4 := by
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show w.im - ε / 4 < w.im + ε / 4 by linarith)
    exact ⟨b, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨a, ha⟩ := hqa
  obtain ⟨b, hb⟩ := hqb
  set q : ℂ := ((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I with hq_def
  have hqw : ‖q - w‖ < ε / 2 := by
    have hre : (q - w).re = (a : ℝ) - w.re := by simp [q]
    have him : (q - w).im = (b : ℝ) - w.im := by simp [q]
    have hnorm_le : ‖q - w‖ ≤ |(q - w).re| + |(q - w).im| := Complex.norm_le_abs_re_add_abs_im (q - w)
    rw [hre, him, abs_sub_comm (a : ℝ) w.re, abs_sub_comm (b : ℝ) w.im] at hnorm_le
    linarith
  obtain ⟨N₀, hN₀⟩ := hzeros a b m hm1
  have hn_ge : N₀ ≤ n N₀ := hn.id_le N₀
  obtain ⟨z, hz_close, hz_zero⟩ := hN₀ (n N₀) hn_ge
  refine ⟨z, ?_, ⟨N₀, hz_zero⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖z - w‖
      = ‖(z - q) + (q - w)‖ := by ring_nf
    _ ≤ ‖z - q‖ + ‖q - w‖ := norm_add_le _ _
    _ < 1 / (m : ℝ) + ε / 2 := add_lt_add hz_close hqw
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring
