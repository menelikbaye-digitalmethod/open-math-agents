import OMAReductions.R_Erdos212_erdos_212_R1

-- Credit: @Oceanswave
/-! Gaussian-rational approximation and squared-distance extraction bridge
(`Erdos212.erdos_212.R1.H1`). -/

private lemma complex_dist_sq (z₁ z₂ : ℂ) :
    dist z₁ z₂ ^ 2 = (z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

theorem OMA.solution : OMA.R_Erdos212_erdos_212_R1.H1 := by
  rintro ⟨x, y, hdense, hrat⟩
  let z : ℕ → ℂ := fun n => ⟨x n, y n⟩
  refine ⟨Set.range z, ?_, ?_⟩
  · rw [Metric.dense_iff]
    intro w ε hε
    obtain ⟨p, hp_lo, hp_hi⟩ := exists_rat_btwn (show w.re - ε / 4 < w.re + ε / 4 by linarith)
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show w.im - ε / 4 < w.im + ε / 4 by linarith)
    set k : ℕ := max 1 (⌈4 / ε⌉₊ + 1)
    have hk1 : 1 ≤ k := le_max_left _ _
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk_lt : 1 / (k : ℝ) < ε / 2 := by
      have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2_nat : ⌈4 / ε⌉₊ + 1 ≤ k := le_max_right 1 _
      have h2' : (⌈4 / ε⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h2_nat
      have h24 : 2 / ε ≤ 4 / ε := div_le_div_of_nonneg_right (by norm_num) hε.le
      have h3 : 2 / ε < (k : ℝ) := by linarith
      rw [div_lt_iff₀ hε] at h3
      rw [div_lt_iff₀ hk_pos]
      linarith
    obtain ⟨n, hn⟩ := hdense p q k hk1
    refine ⟨z n, ?_, ⟨n, rfl⟩⟩
    rw [Metric.mem_ball]
    let wq : ℂ := ⟨(p : ℝ), (q : ℝ)⟩
    have hd1_sq : dist (z n) wq ^ 2 < (1 / (k : ℝ)) ^ 2 := by
      rw [complex_dist_sq]
      simpa [z, wq, div_pow] using hn
    have hd1 : dist (z n) wq < 1 / (k : ℝ) := by
      nlinarith [dist_nonneg (x := z n) (y := wq), show (0 : ℝ) < 1 / (k : ℝ) by positivity]
    have hd2_sq : dist wq w ^ 2 < (ε / 2) ^ 2 := by
      rw [complex_dist_sq]
      have hre : ((p : ℝ) - w.re) ^ 2 < (ε / 4) ^ 2 := by
        nlinarith
      have him : ((q : ℝ) - w.im) ^ 2 < (ε / 4) ^ 2 := by
        nlinarith
      dsimp only [wq]
      nlinarith
    have hd2 : dist wq w < ε / 2 := by
      nlinarith [dist_nonneg (x := wq) (y := w)]
    have htri := dist_triangle (z n) wq w
    linarith
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
    obtain ⟨r, hr_nn, hsq⟩ := hrat m n
    refine ⟨r, ?_⟩
    have hd_sq : dist (z m) (z n) ^ 2 = (r : ℝ) ^ 2 := by
      rw [complex_dist_sq]
      exact hsq
    have hr_r : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_nn
    have hd_nn : 0 ≤ dist (z m) (z n) := dist_nonneg
    nlinarith
