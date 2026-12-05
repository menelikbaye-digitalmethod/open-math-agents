import OMAStatements.S_mo_244449

theorem OMA.solution : type_of% @OMA.S_mo_244449.main := by
  let F : OMA.S_mo_244449.Space → OMA.S_mo_244449.Space :=
    fun p => (-p.1, p.2.2.1, 0, 0)
  let V : OMA.S_mo_244449.Space → ℝ :=
    fun p => p.1 ^ 2
  let x : ℝ → OMA.S_mo_244449.Space :=
    fun t => (Real.exp (-t), t, 1, 0)
  let y : ℝ → OMA.S_mo_244449.Space :=
    fun t => (0, t, 1, 0)
  let fixed : ℝ → OMA.S_mo_244449.Space :=
    fun a => (0, a, 0, 0)
  refine ⟨F, V, x, y, fixed, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    simp [F, fixed]
  · intro a ε hε
    refine ⟨a + ε / 2, by linarith, ?_⟩
    have hdist : dist (fixed (a + ε / 2)) (fixed a) = ε / 2 := by
      simp [fixed, Prod.dist_eq, abs_of_pos hε, le_of_lt (half_pos hε)]
    linarith
  · intro p
    exact sq_nonneg p.1
  · intro p h hh0 hh1
    change (p.1 + h * (-p.1)) ^ 2 ≤ p.1 ^ 2
    have hsub : p.1 ^ 2 - (p.1 + h * (-p.1)) ^ 2 = h * (2 - h) * p.1 ^ 2 := by ring
    have hnn : 0 ≤ h * (2 - h) * p.1 ^ 2 :=
      mul_nonneg (mul_nonneg hh0 (by linarith)) (sq_nonneg p.1)
    linarith
  · intro t
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h2 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have h3 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t (1 : ℝ)
    have h4 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t (0 : ℝ)
    exact h1.prodMk (h2.prodMk (h3.prodMk h4))
  · intro t
    have h1 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t (0 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have h3 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t (1 : ℝ)
    have h4 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t (0 : ℝ)
    simpa [F, y] using h1.prodMk (h2.prodMk (h3.prodMk h4))
  · intro t
    simp [V, y]
  · intro t
    exact sq_pos_of_pos (Real.exp_pos (-t))
  · have hdist : (fun t : ℝ => dist (x t) (y t)) = fun t : ℝ => Real.exp (-t) := by
      funext t
      simp [x, y, Prod.dist_eq, abs_of_pos (Real.exp_pos (-t)),
        le_of_lt (Real.exp_pos (-t))]
    rw [hdist]
    exact Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
  · rintro ⟨p, hp⟩
    have h2 : Filter.Tendsto (fun t : ℝ => t) Filter.atTop (nhds p.2.1) := by
      have hcont : Continuous (fun q : OMA.S_mo_244449.Space => q.2.1) :=
        continuous_fst.comp continuous_snd
      exact (hcont.tendsto p).comp hp
    rw [Metric.tendsto_atTop] at h2
    obtain ⟨N, hN⟩ := h2 1 zero_lt_one
    have hlt := hN (max N (p.2.1 + 2)) (le_max_left _ _)
    rw [Real.dist_eq] at hlt
    have hge : p.2.1 + 2 ≤ max N (p.2.1 + 2) := le_max_right _ _
    have habs : 2 ≤ |max N (p.2.1 + 2) - p.2.1| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    linarith
  · refine ⟨0, 1, ?_⟩
    intro h
    have h2 := congrArg (fun q : OMA.S_mo_244449.Space => q.2.1) h
    norm_num [y] at h2
