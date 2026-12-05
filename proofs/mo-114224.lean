import OMAStatements.S_mo_114224

open scoped InnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter

open OMA.S_mo_114224

private theorem risk_expansion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X Y : E) (a : ℝ) : risk X Y a =
    (1 - a)^2 * ‖X‖^2 + 2 * a * (1 - a) * ⟪X, Y⟫_ℝ + a^2 * ‖Y‖^2 := by
  unfold risk
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem centering {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ℕ → E) (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ Finset.range n, ‖X i - mean X n‖^2 =
      (∑ i ∈ Finset.range n, ‖X i‖^2) - n * ‖mean X n‖^2 := by
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hs : (∑ i ∈ Finset.range n, X i) = (n : ℝ) • mean X n := by
    simp [mean, smul_smul, hnR]
  simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← sum_inner, hs, real_inner_smul_left, real_inner_self_eq_norm_sq,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_114224.main := by
  classical
  intro E _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y
    refine ⟨risk_expansion X Y, ?_, ?_, ?_, ?_⟩
    · by_cases he : X = Y
      · simp [oracle, he]
      · simp only [oracle, if_neg he, Set.mem_Icc]
        constructor <;> simp
    · intro a ha
      rcases ha with ⟨ha0, ha1⟩
      by_cases he : X = Y
      · subst Y
        simp [risk, oracle, ← add_smul]
      · have dpos : 0 < ‖Y-X‖^2 := by
          exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he)))
        let u := (‖X‖^2 - ⟪X,Y⟫_ℝ) / ‖Y-X‖^2
        have hu : ‖Y-X‖^2 * u = ‖X‖^2 - ⟪X,Y⟫_ℝ := by
          dsimp [u]
          field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm he))]
        have hr (b : ℝ) : risk X Y b =
            ‖Y-X‖^2 * (b-u)^2 + (‖X‖^2 - ‖Y-X‖^2 * u^2) := by
          rw [risk_expansion]
          have hd : ‖Y-X‖^2 = ‖Y‖^2 - 2 * ⟪X,Y⟫_ℝ + ‖X‖^2 := by
            rw [norm_sub_sq_real, real_inner_comm]
          linear_combination -b^2 * hd + 2*b * hu
        rw [hr, hr, oracle, if_neg he]
        change ‖Y-X‖^2 * (max 0 (min 1 u)-u)^2 + _ ≤ ‖Y-X‖^2 * (a-u)^2 + _
        apply add_le_add_left
        apply mul_le_mul_of_nonneg_left _ dpos.le
        rcases lt_or_ge u 0 with h | h
        · rw [min_eq_right (by linarith : u ≤ 1), max_eq_left h.le]
          exact pow_le_pow_left₀ (by linarith) (by linarith) 2
        rcases le_or_gt u 1 with h' | h'
        · rw [min_eq_right h', max_eq_right h, sub_self]
          norm_num <;> positivity
        · rw [min_eq_left h'.le, max_eq_right zero_le_one]
          rw [← neg_sq (a-u), ← neg_sq (1-u)]
          exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    · intro he a
      subst Y
      simp [risk, ← add_smul]
    · intro hc
      by_cases he : X = Y
      · subst Y
        rw [real_inner_self_eq_norm_sq] at hc
        simp [oracle, hc]
      · have hd : ‖Y-X‖^2 = ‖X‖^2 + ‖Y‖^2 := by
          rw [norm_sub_sq_real, real_inner_comm, hc]
          ring
        rw [oracle, if_neg he, hd, hc, sub_zero, min_eq_right, max_eq_right]
        · positivity
        · apply div_le_one_of_le₀
          · nlinarith [sq_nonneg ‖Y‖]
          · positivity
  · intro X R n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hmean : mean (fun i ↦ X i - R) n = mean X n - R := by
      simp only [mean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hn0, one_smul]
    unfold sampleVariance
    rw [hmean]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    congr 2
    exact sub_sub_sub_cancel_right (X i) (mean X n) R
  · intro X n hn ho
    have hn' : 0 < n := by omega
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have h : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
      linarith
    have hsum : ‖∑ i ∈ Finset.range n, X i‖^2 = ∑ i ∈ Finset.range n, ‖X i‖^2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      apply Finset.sum_congr rfl
      intro i hi
      rw [inner_sum, Finset.sum_eq_single i]
      · exact real_inner_self_eq_norm_sq _
      · intro j hj hji
        exact ho i hi j hj hji.symm
      · simp [hi]
    rw [sampleVariance, centering X n hn', ← hsum]
    simp only [mean, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
      mul_pow]
    field_simp
  · intro Ω _ μ _ _ _ _ X Y hi hXi hYi hx hy
    rw [L2.inner_def]
    have h := hi.integral_bilin hXi hYi (innerSL ℝ)
    change (∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ) =
      ⟪(∫ ω, X ω ∂μ), (∫ ω, Y ω ∂μ)⟫_ℝ at h
    simpa [hx, hy] using h
  · intro Ω _ μ _ _ _ _ X hi hj hd hs hzero
    have hmean := strong_law_ae X hi hd hs
    let V : ℕ → Ω → ℝ := fun i ω ↦ ‖X i ω‖^2
    have measV : Measurable (fun x : E ↦ ‖x‖^2) := continuous_norm.pow 2 |>.measurable
    have henergy := strong_law_ae V hj (fun i j h ↦ (hd h).comp measV measV)
      (fun i ↦ (hs i).comp measV)
    filter_upwards [hmean, henergy] with ω hm hv
    rw [hzero] at hm
    have hnorm := (hm.norm).pow 2
    have hInv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hRatio : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub hInv).inv₀ (by norm_num : (1-0 : ℝ) ≠ 0)
    have hCombined := hRatio.mul (hv.sub hnorm)
    simp at hCombined
    apply hCombined.congr'
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
    rw [sampleVariance, centering _ n (by omega)]
    simp only [V, mean]
    have hnI : 1 - (n : ℝ)⁻¹ ≠ 0 := by
      rw [ne_eq, sub_eq_zero]
      intro h
      apply hn1
      field_simp [hn0] at h
      linarith
    field_simp
  · intro n m a b s t r hn hm hr ha hb hst
    have hpos : ∀ᶠ k in atTop, 0 < n k ∧ 0 < m k :=
      (hn.eventually (eventually_gt_atTop 0)).and (hm.eventually (eventually_gt_atTop 0))
    have hreform (k : ℕ) (x y : ℝ) (h : 0 < n k ∧ 0 < m k) :
        weight (n k) (m k) x y = x / (x + ((n k : ℝ) / m k) * y) := by
      have hn0 : (n k : ℝ) ≠ 0 := by exact_mod_cast h.1.ne'
      rw [weight]
      conv_rhs => rw [← div_div_div_cancel_right₀ hn0]
      congr 1
      field_simp
    have hs : Tendsto (fun _ : ℕ ↦ s) atTop (𝓝 s) := tendsto_const_nhds
    have ht : Tendsto (fun _ : ℕ ↦ t) atTop (𝓝 t) := tendsto_const_nhds
    have hv := (ha.div (ha.add (hr.mul hb)) hst).sub (hs.div (hs.add (hr.mul ht)) hst)
    simp only [sub_self] at hv
    apply hv.congr'
    filter_upwards [hpos] with k hk
    rw [hreform k _ _ hk, hreform k _ _ hk] <;> rfl
