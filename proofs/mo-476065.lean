import OMAStatements.S_mo_476065

noncomputable section

open Complex Filter MeasureTheory Set Metric
open scoped ENNReal

/- Conrad's candidate: `exp(-z^2 - 1/z^2)`. At `0`, Lean's inverse sends `0` to `0`, so the
value there is `1`. That point is a null set and is not used. -/
private def witness (z : ℂ) : ℂ := exp (-(z ^ 2) - (z ^ 2)⁻¹)

private lemma analyticAt_witness {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ witness z := by
  unfold witness
  refine AnalyticAt.cexp' ?_
  refine AnalyticAt.sub ?_ ?_
  · exact (analyticAt_id.pow 2).neg
  · exact (analyticAt_id.pow 2).inv (pow_ne_zero 2 hz)

private lemma norm_witness_real (x : ℝ) :
    ‖witness (x : ℂ)‖ = Real.exp (-x ^ 2 - (x ^ 2)⁻¹) := by
  unfold witness
  rw [norm_exp]
  congr 1
  have hsq : (x : ℂ) ^ 2 = ((x ^ 2 : ℝ) : ℂ) := (ofReal_pow x 2).symm
  rw [hsq, ← ofReal_inv, sub_re, neg_re, ofReal_re, ofReal_re]

private lemma sq_norm_witness_real_le (x : ℝ) :
    ‖witness (x : ℂ)‖ ^ 2 ≤ Real.exp (-(2 : ℝ) * x ^ 2) := by
  rw [norm_witness_real]
  have hnn : (0 : ℝ) ≤ (x ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg x)
  have hle : -x ^ 2 - (x ^ 2)⁻¹ ≤ -x ^ 2 := by linarith
  have hexp : Real.exp (-x ^ 2 - (x ^ 2)⁻¹) ≤ Real.exp (-x ^ 2) :=
    (Real.exp_le_exp).mpr hle
  calc
    Real.exp (-x ^ 2 - (x ^ 2)⁻¹) ^ 2
        ≤ Real.exp (-x ^ 2) ^ 2 := pow_le_pow_left₀ (Real.exp_nonneg _) hexp 2
    _ = Real.exp (-(2 : ℝ) * x ^ 2) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring

private lemma measurable_witness_real : Measurable fun x : ℝ => witness (x : ℂ) := by
  refine measurable_of_continuousOn_compl_singleton (0 : ℝ) ?_
  refine continuousOn_of_forall_continuousAt ?_
  intro x hx
  rw [mem_compl_iff, mem_singleton_iff] at hx
  exact (analyticAt_witness (ofReal_ne_zero.mpr hx)).continuousAt.comp
    continuous_ofReal.continuousAt

private lemma memLp_witness_real : MemLp (fun x : ℝ => witness (x : ℂ)) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm measurable_witness_real.aestronglyMeasurable]
  refine Integrable.mono' (integrable_exp_neg_mul_sq (b := 2) (by norm_num)) ?_ ?_
  · exact ((continuous_norm.measurable.comp measurable_witness_real).pow_const 2).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_norm_witness_real_le x

private lemma exponent_on_I (n : ℕ) (_hn : n ≠ 0) :
    -(((n : ℂ)⁻¹ * I) ^ 2) - (((n : ℂ)⁻¹ * I) ^ 2)⁻¹ =
      (((n : ℝ) ^ 2 + ((n : ℝ)⁻¹) ^ 2 : ℝ) : ℂ) := by
  set a : ℂ := (n : ℂ)⁻¹ ^ 2
  have hz2 : ((n : ℂ)⁻¹ * I) ^ 2 = -a := by
    simp only [a, mul_pow, I_sq]
    ring
  have hleft : -(((n : ℂ)⁻¹ * I) ^ 2) - (((n : ℂ)⁻¹ * I) ^ 2)⁻¹ = a + a⁻¹ := by
    rw [hz2, neg_inv.symm, neg_neg, sub_neg_eq_add]
  have hpow : a⁻¹ = (n : ℂ) ^ 2 := by
    simp only [a]
    rw [inv_pow, inv_inv]
  rw [hleft, hpow]
  simp only [a]
  rw [add_comm]
  symm
  rw [ofReal_add, ofReal_pow, ofReal_natCast, ofReal_pow, ofReal_inv, ofReal_natCast]

private lemma norm_witness_I (n : ℕ) (hn : n ≠ 0) :
    ‖witness ((n : ℂ)⁻¹ * I)‖ = Real.exp ((n : ℝ) ^ 2 + ((n : ℝ)⁻¹) ^ 2) := by
  unfold witness
  rw [norm_exp, exponent_on_I n hn, ofReal_re]

private lemma tendsto_plus (x : ℝ) (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ => witness ((x : ℂ) + (ε : ℂ) * I))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (witness (x : ℂ))) := by
  refine ((analyticAt_witness (ofReal_ne_zero.mpr hx)).continuousAt.tendsto).comp ?_
  refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
  have hcont : Continuous fun ε : ℝ => (x : ℂ) + (ε : ℂ) * I :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  simpa [zero_mul, add_zero] using hcont.tendsto (0 : ℝ)

private lemma tendsto_minus (x : ℝ) (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ => witness ((x : ℂ) - (ε : ℂ) * I))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (witness (x : ℂ))) := by
  refine ((analyticAt_witness (ofReal_ne_zero.mpr hx)).continuousAt.tendsto).comp ?_
  refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
  have hcont : Continuous fun ε : ℝ => (x : ℂ) - (ε : ℂ) * I :=
    continuous_const.sub (continuous_ofReal.mul continuous_const)
  simpa [zero_mul, sub_zero] using hcont.tendsto (0 : ℝ)

private lemma witness_not_entire :
    ¬ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F univ ∧ EqOn witness F {z : ℂ | z.im ≠ 0} := by
  rintro ⟨F, hF, heq⟩
  have hcont : ContinuousAt F 0 := (hF 0 (mem_univ 0)).continuousAt
  obtain ⟨δ, hδpos, hδ⟩ := continuousAt_iff.mp hcont 1 zero_lt_one
  obtain ⟨N1, hN1⟩ := exists_nat_gt (δ⁻¹)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (‖F 0‖ + 1)
  let N := max N1 N2
  have hN1pos : (0 : ℝ) < N1 := lt_trans (inv_pos.mpr hδpos) hN1
  have hN0 : N ≠ 0 := by
    have : 0 < N1 := by exact_mod_cast hN1pos
    exact ne_of_gt (lt_of_lt_of_le this (Nat.le_max_left _ _))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hNge : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN0
  have hNδ : δ⁻¹ < (N : ℝ) :=
    lt_of_lt_of_le hN1 (Nat.cast_le.mpr (Nat.le_max_left _ _))
  have hNF : ‖F 0‖ + 1 < (N : ℝ) :=
    lt_of_lt_of_le hN2 (Nat.cast_le.mpr (Nat.le_max_right _ _))
  let z : ℂ := (N : ℂ)⁻¹ * I
  have hzset : z ∈ {w : ℂ | w.im ≠ 0} := by
    rw [mem_ofPred]
    have him : z.im = (N : ℝ)⁻¹ := by
      rw [show z = (N : ℂ)⁻¹ * I from rfl, mul_I_im, ← ofReal_natCast N, ← ofReal_inv, ofReal_re]
    rw [him]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr hN0)
  have hFz : F z = witness z := (heq hzset).symm
  have hdistz : dist z 0 < δ := by
    rw [dist_eq_norm, sub_zero]
    have hnormz : ‖z‖ = (N : ℝ)⁻¹ := by
      rw [show z = (N : ℂ)⁻¹ * I from rfl, norm_mul, norm_I, mul_one, norm_inv, norm_natCast]
    rw [hnormz, inv_lt_iff_one_lt_mul₀ hNpos, mul_comm]
    have hdiv : 1 / δ < (N : ℝ) := by simpa [one_div] using hNδ
    exact (div_lt_iff₀ hδpos).mp hdiv
  have hsmall : ‖F z‖ < ‖F 0‖ + 1 := by
    have hdistF : dist (F z) (F 0) < 1 := hδ hdistz
    calc
      ‖F z‖ = ‖F z - F 0 + F 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖F z - F 0‖ + ‖F 0‖ := norm_add_le _ _
      _ = dist (F z) (F 0) + ‖F 0‖ := by rw [← dist_eq_norm]
      _ < ‖F 0‖ + 1 := by linarith
  have hbig : ‖F 0‖ + 1 < ‖F z‖ := by
    rw [hFz, norm_witness_I N hN0]
    calc
      ‖F 0‖ + 1 < (N : ℝ) := hNF
      _ ≤ (N : ℝ) ^ 2 := by
          rw [sq]
          exact le_mul_of_one_le_left (Nat.cast_nonneg N) hNge
      _ < 1 + (N : ℝ) ^ 2 := by linarith
      _ ≤ 1 + ((N : ℝ) ^ 2 + ((N : ℝ)⁻¹) ^ 2) := by
          linarith [sq_nonneg ((N : ℝ)⁻¹)]
      _ = ((N : ℝ) ^ 2 + ((N : ℝ)⁻¹) ^ 2) + 1 := by rw [add_comm]
      _ ≤ Real.exp ((N : ℝ) ^ 2 + ((N : ℝ)⁻¹) ^ 2) := Real.add_one_le_exp _
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476065.main) := by
  intro H
  have hdom : AnalyticOnNhd ℂ witness {z : ℂ | z.im ≠ 0} := by
    intro z hz
    exact analyticAt_witness (fun hz0 => hz (by simp [hz0]))
  have hhyp :
      ∃ p : ℝ≥0∞, (1 : ℝ≥0∞) < p ∧ p < ∞ ∧
        ∃ fPlus fMinus : ℝ → ℂ,
          (∀ᵐ x : ℝ, Tendsto (fun ε : ℝ => witness ((x : ℂ) + (ε : ℂ) * I))
            (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (fPlus x))) ∧
          (∀ᵐ x : ℝ, Tendsto (fun ε : ℝ => witness ((x : ℂ) - (ε : ℂ) * I))
            (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (fMinus x))) ∧
          MemLp fPlus p volume ∧
          MemLp fMinus p volume ∧
          fPlus =ᵐ[volume] fMinus := by
    refine ⟨2, ENNReal.one_lt_two, ENNReal.ofNat_lt_top,
      fun x => witness (x : ℂ), fun x => witness (x : ℂ), ?_, ?_, ?_, ?_, ?_⟩
    · filter_upwards [Measure.ae_ne (volume : Measure ℝ) (0 : ℝ)] with x hx
      exact tendsto_plus x hx
    · filter_upwards [Measure.ae_ne (volume : Measure ℝ) (0 : ℝ)] with x hx
      exact tendsto_minus x hx
    · exact memLp_witness_real
    · exact memLp_witness_real
    · exact Eventually.of_forall fun _ => rfl
  rcases H witness hdom hhyp with ⟨F, hF, heq⟩
  exact witness_not_entire ⟨F, hF, heq⟩

end
