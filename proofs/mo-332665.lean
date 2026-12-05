import OMAStatements.S_mo_332665

open Filter MeasureTheory Set
open scoped ENat ENNReal Topology

open OMA.S_mo_332665

theorem OMA.solution : type_of% @OMA.S_mo_332665.main := by
  -- Shift the diagonal along the horizontal axis, with a Gaussian profile transverse to it.
  let g (n : ℕ) (p : ℝ × ℝ) : ℝ := 2 * Real.exp (-(n : ℝ) * p.2 ^ 2)
  let F (n : ℕ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    !![p.1 + g n p, -p.2; p.2, p.1 + g n p]
  have hg (n : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (g n) := by
    dsimp [g]
    fun_prop
  have hdisk : IsCompact disk := by
    refine (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)).of_isClosed_subset ?_ ?_
    · exact isClosed_le (by fun_prop) continuous_const
    · intro p hp
      change p.1 ^ 2 + p.2 ^ 2 ≤ 1 at hp
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  refine ⟨F, ?_, ?_, ?_⟩
  · intro n i j
    have hdiag : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × ℝ => p.1 + g n p) :=
      contDiff_fst.add (hg n)
    fin_cases i <;> fin_cases j
    · exact hdiag.contDiffOn
    · exact (contDiff_snd.neg).contDiffOn
    · exact contDiff_snd.contDiffOn
    · exact hdiag.contDiffOn
  · intro n p hp
    change p.1 ^ 2 + p.2 ^ 2 ≤ 1 at hp
    simp [F, Matrix.det_fin_two]
    by_cases h : p.2 = 0
    · have hpos : 0 < p.1 + g n p := by
        have hx : -1 ≤ p.1 := by nlinarith [sq_nonneg p.2]
        simp [g, h]
        linarith
      rw [h]
      nlinarith
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (p.1 + g n p)]
  · have herr (n : ℕ) (p : ℝ × ℝ) :
        (∑ i : Fin 2, ∑ j : Fin 2, (F n p i j - matrixField p i j) ^ 2) =
          2 * (g n p) ^ 2 := by
      simp [F, matrixField, Fin.sum_univ_two]
      ring
    simp_rw [herr]
    have hnull : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict disk), p.2 ≠ 0 := by
      apply ae_restrict_of_ae
      rw [Measure.volume_eq_prod]
      refine (Measure.ae_prod_iff_ae_ae (by measurability)).2 ?_
      exact Eventually.of_forall fun _ => by
        simp [ae_iff]
    have hfin : (∫⁻ _ : ℝ × ℝ in disk, (8 : ℝ≥0∞)) ≠ ⊤ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_ne_top (by norm_num) hdisk.measure_lt_top.ne
    have hlim : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict disk),
        Tendsto (fun n => ENNReal.ofReal (2 * (g n p) ^ 2)) atTop (𝓝 0) := by
      filter_upwards [hnull] with p hp
      have hp' : 0 < p.2 ^ 2 := sq_pos_of_ne_zero hp
      have hexp : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ) * p.2 ^ 2)) atTop (𝓝 0) := by
        have hmul : Tendsto (fun n : ℕ => (n : ℝ) * p.2 ^ 2) atTop atTop :=
          (tendsto_mul_const_atTop_of_pos hp').2 (tendsto_natCast_atTop_atTop (R := ℝ))
        have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)
        change Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) * p.2 ^ 2))) atTop (𝓝 0) at ht
        simpa only [neg_mul] using ht
      have hgp : Tendsto (fun n => g n p) atTop (𝓝 0) := by
        simpa [g] using hexp.const_mul (2 : ℝ)
      have he := ENNReal.tendsto_ofReal ((hgp.pow 2).const_mul (2 : ℝ))
      simpa using he
    simpa using tendsto_lintegral_of_dominated_convergence (μ := volume.restrict disk)
      (f := fun _ => 0) (fun _ => 8)
      (fun n => by fun_prop)
      (fun n => Eventually.of_forall fun p => by
        have he : Real.exp (-(n : ℝ) * p.2 ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (Nat.cast_nonneg n)) (sq_nonneg p.2))
        have h0 : 0 ≤ g n p := mul_nonneg (by norm_num) (Real.exp_pos _).le
        have h2 : g n p ≤ 2 := by dsimp [g]; linarith
        change ENNReal.ofReal _ ≤ 8
        rw [← ENNReal.ofReal_ofNat 8]
        exact ENNReal.ofReal_le_ofReal (by
          nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by positivity : 0 ≤ 2 + g n p)]))
      hfin hlim
