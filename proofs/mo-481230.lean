import OMAStatements.S_mo_481230

/-!
Disproof for mo-481230. Write t = c - 1, A(x) = sum a_k x^k and B(x) = sum b_k x^k with
b_k = a_k / ((k+1)(k+2)). The partial sums of sum a_k g_{c;k}(z) are
2 (t-z)^2 B_n(t-z) + (2-c+z)^2 A_n(z) / 2 + 2 (2-c+z) L_n - 2 D_n,
with L_n and D_n the partial sums of sum a_k/(k+1) and sum b_k. Both A and B have radius of
convergence at least 1, so L_n and D_n converge, to L and D. The function
H(z) = 2 (t-z)^2 B(t-z) + (2-c+z)^2 A(z) / 2 + 2 (2-c+z) L - 2 D is analytic on (c-2, 1) and equals
1 on (0, 1), hence on (c-2, 1). As z decreases to c-2, Abel's limit theorem gives B(t-z) -> D, so
H(z) -> 0. This contradicts H = 1.
-/

open Filter Topology OMA.S_mo_481230

theorem OMA.mo481230_term (a : ℕ → ℝ) (ρ s : ℝ)
    (h : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, a k * ρ ^ k) atTop (𝓝 s)) :
    Tendsto (fun n => a n * ρ ^ n) atTop (𝓝 0) := by
  have h1 := (h.comp (tendsto_add_atTop_nat 1)).sub h
  simpa [Finset.sum_range_succ] using h1

/-- A real power series whose terms tend to zero at every point of (0, 1) has an analytic sum on
(-1, 1). -/
theorem OMA.mo481230_series (a : ℕ → ℝ)
    (h : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → Tendsto (fun n => a n * ρ ^ n) atTop (𝓝 0)) :
    ∃ A : ℝ → ℝ, (∀ x : ℝ, |x| < 1 → AnalyticAt ℝ A x) ∧
      ∀ x : ℝ, |x| < 1 → HasSum (fun n => a n * x ^ n) (A x) := by
  have hrad : 1 ≤ (FormalMultilinearSeries.ofScalars ℝ a).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    have hρ0 : (0 : ℝ) < ((r : ℝ) + 1) / 2 := by positivity
    obtain ⟨ρ, hρ⟩ : ∃ ρ : NNReal, (ρ : ℝ) = ((r : ℝ) + 1) / 2 := ⟨⟨_, hρ0.le⟩, rfl⟩
    have hle : (r : ENNReal) ≤ (ρ : ENNReal) := by
      rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, hρ]
      linarith
    refine hle.trans (FormalMultilinearSeries.le_radius_of_tendsto _ (l := 0) ?_)
    have h0 := tendsto_zero_iff_norm_tendsto_zero.mp (h (ρ : ℝ) (hρ ▸ hρ0) (by rw [hρ]; linarith))
    refine h0.congr fun n => ?_
    simp
  have hball := (FormalMultilinearSeries.ofScalars ℝ a).hasFPowerSeriesOnBall
    (lt_of_lt_of_le one_pos hrad)
  have hmem : ∀ x : ℝ, |x| < 1 →
      x ∈ Metric.eball (0 : ℝ) (FormalMultilinearSeries.ofScalars ℝ a).radius := by
    intro x hx
    rw [mem_eball_zero_iff]
    refine lt_of_lt_of_le ?_ hrad
    rw [← ofReal_norm, ENNReal.ofReal_lt_one, Real.norm_eq_abs]
    exact hx
  refine ⟨(FormalMultilinearSeries.ofScalars ℝ a).sum, fun x hx => hball.analyticOnNhd x (hmem x hx),
    fun x hx => ?_⟩
  have hs := hball.hasSum (hmem x hx)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using hs

theorem OMA.mo481230_split (c : ℝ) (a : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    ∑ k ∈ Finset.range n, a k * g c k z =
      2 * (c - 1 - z) ^ 2 *
          ∑ k ∈ Finset.range n, a k / (((k : ℝ) + 1) * ((k : ℝ) + 2)) * (c - 1 - z) ^ k +
        (2 - c + z) ^ 2 / 2 * ∑ k ∈ Finset.range n, a k * z ^ k +
        (2 * (2 - c + z) * ∑ k ∈ Finset.range n, a k / ((k : ℝ) + 1) -
          2 * ∑ k ∈ Finset.range n, a k / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  unfold g
  field_simp
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481230.main) := by
  rintro ⟨c, a, ⟨hc1, hc2⟩, h⟩
  have ha0 : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → Tendsto (fun n => a n * ρ ^ n) atTop (𝓝 0) := by
    intro ρ h0 h1
    obtain ⟨-, s, -, hs⟩ := h ρ ⟨h0, h1⟩
    exact OMA.mo481230_term a ρ s hs
  have hb0 : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      Tendsto (fun n => a n / (((n : ℝ) + 1) * ((n : ℝ) + 2)) * ρ ^ n) atTop (𝓝 0) := by
    intro ρ h0 h1
    refine squeeze_zero_norm (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp (ha0 ρ h0 h1))
    have hden : (1 : ℝ) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [div_mul_eq_mul_div, norm_div, Real.norm_of_nonneg (zero_le_one.trans hden)]
    exact div_le_self (norm_nonneg _) hden
  obtain ⟨A, hAan, hAsum⟩ := OMA.mo481230_series a ha0
  obtain ⟨B, hBan, hBsum⟩ := OMA.mo481230_series _ hb0
  -- the two power series arguments stay in (-1, 1)
  have hin : ∀ z : ℝ, c - 2 < z → z < 1 → |z| < 1 ∧ |c - 1 - z| < 1 := by
    intro z hz1 hz2
    constructor <;> rw [abs_lt] <;> constructor <;> linarith
  -- convergence of the remainder 2 (2-c+z) L_n - 2 D_n at each z in (0, 1)
  have hW : ∀ z : ℝ, 0 < z → z < 1 →
      Tendsto (fun n : ℕ => 2 * (2 - c + z) * ∑ k ∈ Finset.range n, a k / ((k : ℝ) + 1) -
        2 * ∑ k ∈ Finset.range n, a k / (((k : ℝ) + 1) * ((k : ℝ) + 2))) atTop
        (𝓝 (1 - 2 * (c - 1 - z) ^ 2 * B (c - 1 - z) - (2 - c + z) ^ 2 / 2 * A z)) := by
    intro z h0 h1
    obtain ⟨hz, hzt⟩ := hin z (by linarith) h1
    have hS := (h z ⟨h0, h1⟩).1
    have hBn := ((hBsum _ hzt).tendsto_sum_nat).const_mul (2 * (c - 1 - z) ^ 2)
    have hAn := ((hAsum _ hz).tendsto_sum_nat).const_mul ((2 - c + z) ^ 2 / 2)
    refine ((hS.sub hBn).sub hAn).congr fun n => ?_
    rw [OMA.mo481230_split]
    ring
  have hL : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, a k / ((k : ℝ) + 1)) atTop
      (𝓝 ((1 - 2 * (c - 1 - 3 / 4) ^ 2 * B (c - 1 - 3 / 4) - (2 - c + 3 / 4) ^ 2 / 2 * A (3 / 4)) -
        (1 - 2 * (c - 1 - 1 / 4) ^ 2 * B (c - 1 - 1 / 4) - (2 - c + 1 / 4) ^ 2 / 2 * A (1 / 4)))) := by
    refine ((hW (3 / 4) (by norm_num) (by norm_num)).sub
      (hW (1 / 4) (by norm_num) (by norm_num))).congr fun n => ?_
    ring
  obtain ⟨L, hL⟩ : ∃ L, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, a k / ((k : ℝ) + 1)) atTop
      (𝓝 L) := ⟨_, hL⟩
  have hD : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, a k / (((k : ℝ) + 1) * ((k : ℝ) + 2)))
      atTop (𝓝 ((2 * (2 - c + 1 / 4) * L -
        (1 - 2 * (c - 1 - 1 / 4) ^ 2 * B (c - 1 - 1 / 4) - (2 - c + 1 / 4) ^ 2 / 2 * A (1 / 4))) /
          2)) := by
    refine (((hL.const_mul (2 * (2 - c + 1 / 4))).sub
      (hW (1 / 4) (by norm_num) (by norm_num))).div_const 2).congr fun n => ?_
    ring
  obtain ⟨D, hD⟩ : ∃ D, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
      a k / (((k : ℝ) + 1) * ((k : ℝ) + 2))) atTop (𝓝 D) := ⟨_, hD⟩
  -- the limit identity on (0, 1)
  have hH1 : ∀ z : ℝ, 0 < z → z < 1 →
      2 * (c - 1 - z) ^ 2 * B (c - 1 - z) + (2 - c + z) ^ 2 / 2 * A z +
        (2 * (2 - c + z) * L - 2 * D) = 1 := by
    intro z h0 h1
    obtain ⟨hz, hzt⟩ := hin z (by linarith) h1
    have hS := (h z ⟨h0, h1⟩).1
    have hBn := ((hBsum _ hzt).tendsto_sum_nat).const_mul (2 * (c - 1 - z) ^ 2)
    have hAn := ((hAsum _ hz).tendsto_sum_nat).const_mul ((2 - c + z) ^ 2 / 2)
    have hlim := (hBn.add hAn).add ((hL.const_mul (2 * (2 - c + z))).sub (hD.const_mul 2))
    refine tendsto_nhds_unique (hlim.congr fun n => ?_) hS
    rw [OMA.mo481230_split]
  -- analytic continuation to (c - 2, 1)
  have hHan : AnalyticOnNhd ℝ (fun z : ℝ => 2 * (c - 1 - z) ^ 2 * B (c - 1 - z) +
      (2 - c + z) ^ 2 / 2 * A z + (2 * (2 - c + z) * L - 2 * D)) (Set.Ioo (c - 2) 1) := by
    intro z hz
    obtain ⟨hz1, hzt⟩ := hin z hz.1 hz.2
    have hlin : AnalyticAt ℝ (fun z : ℝ => c - 1 - z) z := analyticAt_const.sub analyticAt_id
    have hlin2 : AnalyticAt ℝ (fun z : ℝ => 2 - c + z) z := analyticAt_const.add analyticAt_id
    have hBc : AnalyticAt ℝ (fun z : ℝ => B (c - 1 - z)) z := (hBan _ hzt).fun_comp hlin
    exact (((analyticAt_const.mul (hlin.pow 2)).mul hBc).add
      (((hlin2.pow 2).div analyticAt_const (by norm_num)).mul (hAan z hz1))).add
      (((analyticAt_const.mul hlin2).mul analyticAt_const).sub analyticAt_const)
  have hEq := hHan.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => (1 : ℝ)) analyticOnNhd_const
    isPreconnected_Ioo (z₀ := 1 / 2) ⟨by linarith, by norm_num⟩
    (by
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
        with z hz
      exact hH1 z hz.1 hz.2)
  -- the limit at the left end point
  have hx : Tendsto (fun z : ℝ => c - 1 - z) (𝓝[>] (c - 2)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous fun z : ℝ => c - 1 - z := continuous_const.sub continuous_id
      have := hcont.tendsto (c - 2)
      rw [show c - 1 - (c - 2) = 1 by ring] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : c - 2 < z := hz
      show c - 1 - z < 1
      linarith
  have hB1 : Tendsto B (𝓝[<] 1) (𝓝 D) := by
    refine (Real.tendsto_tsum_powerSeries_nhdsWithin_lt hD).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
    exact (hBsum x (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)).tsum_eq
  have hBlim : Tendsto (fun z : ℝ => B (c - 1 - z)) (𝓝[>] (c - 2)) (𝓝 D) := hB1.comp hx
  have hAlim : Tendsto A (𝓝[>] (c - 2)) (𝓝 (A (c - 2))) :=
    ((hAan (c - 2) (abs_lt.mpr ⟨by linarith, by linarith⟩)).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  have hd : Tendsto (fun z : ℝ => 2 - c + z) (𝓝[>] (c - 2)) (𝓝 0) := by
    have hcont : Continuous fun z : ℝ => 2 - c + z := continuous_const.add continuous_id
    have := hcont.tendsto (c - 2)
    rw [show 2 - c + (c - 2) = 0 by ring] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto (fun z : ℝ => 2 * (c - 1 - z) ^ 2 * B (c - 1 - z) +
      (2 - c + z) ^ 2 / 2 * A z + (2 * (2 - c + z) * L - 2 * D)) (𝓝[>] (c - 2)) (𝓝 0) := by
    have h1 := ((((hx.mono_right nhdsWithin_le_nhds).pow 2).const_mul 2).mul hBlim).add
      ((((hd.pow 2).div_const 2).mul hAlim).add
        (((hd.const_mul 2).mul_const L).sub (tendsto_const_nhds (x := 2 * D))))
    refine (h1.congr fun z => by ring).mono_right ?_
    rw [show (2 * 1 ^ 2 * D + ((0 : ℝ) ^ 2 / 2 * A (c - 2) + (2 * 0 * L - 2 * D))) = 0 by ring]
  have hlim1 : Tendsto (fun z : ℝ => 2 * (c - 1 - z) ^ 2 * B (c - 1 - z) +
      (2 - c + z) ^ 2 / 2 * A z + (2 * (2 - c + z) * L - 2 * D)) (𝓝[>] (c - 2)) (𝓝 1) := by
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : c - 2 < 1)] with z hz
    exact (hEq hz).symm
  exact zero_ne_one (tendsto_nhds_unique hlim0 hlim1)
