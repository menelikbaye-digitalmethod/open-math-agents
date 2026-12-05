import OMAStatements.S_oeis_a081760

open OMA.S_oeis_a081760 Metric

private noncomputable def f (z : ℂ) : ℂ := (1 - z)⁻¹

private theorem halfPlane_subset_image : {w : ℂ | 1 / 2 < w.re} ⊆ f '' D := by
  intro w hw
  change (1 : ℝ) / 2 < w.re at hw
  have hw0 : w ≠ 0 := by
    intro h
    norm_num [h] at hw
  have hsq : ‖w - 1‖ ^ 2 < ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
    simp
    linarith
  have hn : ‖w - 1‖ < ‖w‖ := by
    nlinarith [norm_nonneg (w - 1), norm_nonneg w]
  refine ⟨(w - 1) / w, ?_, ?_⟩
  · simpa [D, mem_ball, dist_zero_right, norm_div] using
      (div_lt_one (norm_pos_iff.mpr hw0)).mpr hn
  · have h : 1 - (w - 1) / w = w⁻¹ := by
      field_simp
      ring
    simp [f, h]

private theorem radius_zero : R f = 0 := by
  unfold R
  rw [csSup_of_not_bddAbove, Real.sSup_empty]
  rintro ⟨b, hb⟩
  let r : ℝ := max b 0 + 1
  have hr : 0 ≤ r := by
    dsimp [r]
    linarith [le_max_right b 0]
  have hm : r ∈ {r : ℝ | 0 ≤ r ∧ ∃ c : ℂ, ball c r ⊆ f '' D} := by
    refine ⟨hr, (↑(r + 1) : ℂ), ?_⟩
    intro w hw
    apply halfPlane_subset_image
    have hdist : ‖w - (↑(r + 1) : ℂ)‖ < r := by
      simpa [mem_ball, dist_eq_norm] using hw
    have hre := (neg_le_neg (Complex.abs_re_le_norm (w - (↑(r + 1) : ℂ)))).trans
      (neg_abs_le _)
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    change (1 : ℝ) / 2 < w.re
    linarith
  have hbr := hb hm
  dsimp [r] at hbr
  linarith [le_max_left b 0]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a081760.main) := by
  have hd : DifferentiableOn ℂ f D := by
    intro z hz
    have hz1 : 1 - z ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      subst z
      simp [D, mem_ball, dist_zero_right] at hz
    exact (((differentiableAt_const (c := (1 : ℂ))).sub differentiableAt_id).inv hz1).differentiableWithinAt
  have hderiv : deriv f 0 = 1 := by
    have h := ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (0 : ℂ))).inv
      (by norm_num : (1 : ℂ) - 0 ≠ 0)
    change HasDerivAt f (-(0 - 1) / ((1 : ℂ) - 0) ^ 2) 0 at h
    have hf : HasDerivAt f 1 0 := by
      simpa only [sub_zero, one_pow, div_one, zero_sub, neg_neg] using h
    exact hf.deriv
  have hmem : 0 ∈ {x : ℝ | ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧
      deriv g 0 = 1 ∧ x = R g} := ⟨f, hd, hderiv, radius_zero.symm⟩
  have hle : landau ≤ 0 := by
    unfold landau
    by_cases hb : BddBelow {x : ℝ | ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧
        deriv g 0 = 1 ∧ x = R g}
    · exact csInf_le hb hmem
    · rw [csInf_of_not_bddBelow hb, Real.sInf_empty]
  intro he
  rw [he] at hle
  exact (not_lt_of_ge hle) (by positivity)
