import OMAStatements.S_mo_288937

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_288937.main := by
  rintro ⟨f, a, -, hpos, hsmooth, -, -, hint⟩
  obtain ⟨z, hz1, hz2⟩ := hint (1 / 4 : ℂ) (by norm_num) (by norm_num)
  have hfc : ContinuousOn f (Set.Ioi 0) := (hsmooth 0).continuousOn
  set F : ℝ → ℝ := fun x => ∫ t in (1 : ℝ)..x, f t ^ 2 with hF
  set g : ℝ → ℝ := fun x => f x * Real.exp (F x / 4) with hg
  have key : ∀ x : ℝ,
      (f x : ℂ) * Complex.exp ((1 / 4 : ℂ) * ((∫ t in (1 : ℝ)..x, f t ^ 2 : ℝ) : ℂ))
        = ((g x : ℝ) : ℂ) := by
    intro x
    simp only [hg, hF, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div]
    congr 2
    push_cast
    ring
  have hgpos : ∀ x : ℝ, 0 < x → 0 < g x := fun x hx =>
    mul_pos (hpos x hx) (Real.exp_pos _)
  have hcont : ∀ R : ℝ, 1 ≤ R → ContinuousOn g (Set.Icc 1 R) := by
    intro R hR
    have hsub : Set.Icc (1 : ℝ) R ⊆ Set.Ioi 0 := fun x hx =>
      lt_of_lt_of_le one_pos hx.1
    have hf1 : ContinuousOn f (Set.Icc 1 R) := hfc.mono hsub
    have hf2 : ContinuousOn (fun t => f t ^ 2) (Set.uIcc 1 R) := by
      rw [Set.uIcc_of_le hR]
      exact hf1.pow 2
    have hFc : ContinuousOn F (Set.uIcc 1 R) :=
      intervalIntegral.continuousOn_primitive_interval
        (hf2.integrableOn_compact isCompact_uIcc)
    rw [Set.uIcc_of_le hR] at hFc
    exact hf1.mul ((hFc.div_const 4).rexp)
  have hint1 : ∀ R : ℝ, 1 ≤ R → ∀ c d : ℝ, c ∈ Set.Icc 1 R → d ∈ Set.Icc 1 R →
      IntervalIntegrable g MeasureTheory.volume c d := by
    intro R hR c d hc hd
    apply ContinuousOn.intervalIntegrable
    apply (hcont R hR).mono
    intro x hx
    rcases Set.mem_uIcc.mp hx with h | h
    · exact ⟨le_trans hc.1 h.1, le_trans h.2 hd.2⟩
    · exact ⟨le_trans hd.1 h.1, le_trans h.2 hc.2⟩
  have conv : ∀ c d : ℝ,
      (∫ x in c..d,
        (f x : ℂ) * Complex.exp ((1 / 4 : ℂ) * ((∫ t in (1 : ℝ)..x, f t ^ 2 : ℝ) : ℂ)))
        = ((∫ x in c..d, g x : ℝ) : ℂ) := by
    intro c d
    simp_rw [key]
    exact intervalIntegral.integral_ofReal
  simp_rw [conv] at hz1 hz2
  have h1 : Tendsto (fun ε : ℝ => ∫ x in ε..(1 : ℝ), g x) (𝓝[>] 0) (𝓝 z.re) := by
    have := (Complex.continuous_re.tendsto z).comp hz1
    simpa [Function.comp_def] using this
  have h2 : Tendsto (fun R : ℝ => ∫ x in (1 : ℝ)..R, g x) atTop (𝓝 (-z.re)) := by
    have := (Complex.continuous_re.tendsto (-z)).comp hz2
    simpa [Function.comp_def] using this
  have hzre : 0 ≤ z.re := by
    apply ge_of_tendsto h1
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
    filter_upwards [hmem] with ε hε
    apply intervalIntegral.integral_nonneg hε.2.le
    intro u hu
    exact (hgpos u (lt_of_lt_of_le hε.1 hu.1)).le
  have hc : 0 < ∫ x in (1 : ℝ)..2, g x := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact hint1 2 (by norm_num) 1 2 ⟨le_refl _, by norm_num⟩ ⟨by norm_num, le_refl _⟩
    · intro x hx
      exact hgpos x (lt_trans one_pos hx.1)
    · norm_num
  have hlow : (∫ x in (1 : ℝ)..2, g x) ≤ -z.re := by
    apply ge_of_tendsto h2
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
    have hR1 : (1 : ℝ) ≤ R := le_trans (by norm_num) hR
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint1 R hR1 1 2 ⟨le_refl _, hR1⟩ ⟨by norm_num, hR⟩)
      (hint1 R hR1 2 R ⟨by norm_num, hR⟩ ⟨hR1, le_refl _⟩)]
    have : 0 ≤ ∫ x in (2 : ℝ)..R, g x := by
      apply intervalIntegral.integral_nonneg hR
      intro u hu
      exact (hgpos u (lt_of_lt_of_le (by norm_num) hu.1)).le
    linarith
  linarith
