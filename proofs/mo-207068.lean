import OMAStatements.S_mo_207068

namespace OMA.P_mo_207068

private lemma pow_four_integrable_and_integral {h : ℝ → ℝ} (hcont : Continuous h) {c : ℝ}
    (hc : 0 ≤ c)
    (he : MeasureTheory.eLpNorm h (ENNReal.ofReal 4) MeasureTheory.volume = ENNReal.ofReal c) :
    MeasureTheory.Integrable (fun x => h x ^ 4) MeasureTheory.volume ∧
      ∫ x, h x ^ 4 = c ^ 4 := by
  have hp0 : ENNReal.ofReal 4 ≠ 0 := by norm_num
  have hp_top : ENNReal.ofReal 4 ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_real : (ENNReal.ofReal 4).toReal = 4 := by norm_num
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top, hp_real] at he
  have hpow4 : ∀ y : ℝ, ‖y‖ₑ ^ (4 : ℝ) = ENNReal.ofReal (y ^ 4) := by
    intro y
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg y) (by norm_num)]
    congr 1
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc |y| ^ 4 = (|y| ^ 2) ^ 2 := by ring
      _ = (y ^ 2) ^ 2 := by rw [sq_abs]
      _ = y ^ 4 := by ring
  have he4 : ((∫⁻ x, ‖h x‖ₑ ^ (4 : ℝ) ∂MeasureTheory.volume) ^ (1 / (4 : ℝ))) ^ (4 : ℝ) =
      (ENNReal.ofReal c) ^ (4 : ℝ) := congrArg (· ^ (4 : ℝ)) he
  rw [← ENNReal.rpow_mul] at he4
  have hone : (1 / (4 : ℝ)) * 4 = 1 := by norm_num
  rw [hone, ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg hc (by norm_num)] at he4
  have hpow_c : c ^ (4 : ℝ) = c ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow_c] at he4
  simp_rw [hpow4] at he4
  have hcont4 : Continuous (fun x => h x ^ 4) := hcont.pow 4
  have hnonneg : ∀ x, 0 ≤ h x ^ 4 := fun x => by
    have : h x ^ 4 = (h x ^ 2) ^ 2 := by ring
    rw [this]
    positivity
  refine ⟨⟨hcont4.aestronglyMeasurable, ?_⟩, ?_⟩
  · change ∫⁻ x, ‖h x ^ 4‖ₑ ∂MeasureTheory.volume < ⊤
    have hnorm4 : ∀ x, ‖h x ^ 4‖ₑ = ENNReal.ofReal (h x ^ 4) := fun x => by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hnonneg x)]
    simp_rw [hnorm4]
    rw [he4]
    exact ENNReal.ofReal_lt_top
  · rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnonneg)
      hcont4.aestronglyMeasurable, he4, ENNReal.toReal_ofReal (by positivity)]

private lemma exists_small_on_Ioc {g H : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hH_int : MeasureTheory.IntegrableOn H (Set.Ioc c d) MeasureTheory.volume)
    (hg_le : ∀ x, |g x| ≤ H x)
    (h_int_lt : ∫ x in Set.Ioc c d, H x < d - c) :
    ∃ x ∈ Set.Ioc c d, |g x| < 1 := by
  by_contra hnb
  push Not at hnb
  have h_le : ∀ x ∈ Set.Ioc c d, (1 : ℝ) ≤ H x := fun x hx => le_trans (hnb x hx) (hg_le x)
  have h1_int : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc c d)
      MeasureTheory.volume := continuous_const.integrableOn_Ioc
  have hmono := MeasureTheory.setIntegral_mono_on h1_int hH_int measurableSet_Ioc h_le
  rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le hcd, smul_eq_mul, mul_one] at hmono
  linarith

end OMA.P_mo_207068

open OMA.S_mo_207068 OMA.P_mo_207068 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207068.main) := by
  intro hmain
  let a : ℕ → ℝ := fun n => if n = 1 then 10 else 1
  have ha : ∀ n, 0 < a n := fun n => by dsimp [a]; split_ifs <;> norm_num
  obtain ⟨f, hf, hnorms⟩ := hmain 4 a (by norm_num) (by norm_num) ha
  have hf0 : Continuous f := by
    simpa using hf.continuous_iteratedDeriv 0 (WithTop.coe_le_coe.mpr le_top)
  have hf1 : Continuous (deriv f) := by
    simpa [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (WithTop.coe_le_coe.mpr le_top)
  have hf2 : Continuous (deriv (deriv f)) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      hf.continuous_iteratedDeriv 2 (WithTop.coe_le_coe.mpr le_top)
  have hd0 : Differentiable ℝ f := by
    simpa using hf.differentiable_iteratedDeriv 0 (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 0))
  have hd1 : Differentiable ℝ (deriv f) := by
    simpa [iteratedDeriv_one] using
      hf.differentiable_iteratedDeriv 1 (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 1))
  have hnorm0 : MeasureTheory.eLpNorm f (ENNReal.ofReal 4) MeasureTheory.volume =
      ENNReal.ofReal 1 := by
    simpa [a] using hnorms 0
  have hnorm1 : MeasureTheory.eLpNorm (deriv f) (ENNReal.ofReal 4) MeasureTheory.volume =
      ENNReal.ofReal 10 := by
    simpa [a, iteratedDeriv_one] using hnorms 1
  have hnorm2 : MeasureTheory.eLpNorm (deriv (deriv f)) (ENNReal.ofReal 4) MeasureTheory.volume =
      ENNReal.ofReal 1 := by
    simpa [a, iteratedDeriv_succ, iteratedDeriv_one] using hnorms 2
  obtain ⟨hint0, hval0⟩ := pow_four_integrable_and_integral hf0 (by norm_num) hnorm0
  obtain ⟨hint1, hval1⟩ := pow_four_integrable_and_integral hf1 (by norm_num) hnorm1
  obtain ⟨hint2, hval2⟩ := pow_four_integrable_and_integral hf2 (by norm_num) hnorm2
  have htend : Filter.Tendsto (fun K : ℝ => ∫ x in (-K)..K, deriv f x ^ 4)
      Filter.atTop (nhds (10 ^ 4)) := by
    simpa [hval1] using
      MeasureTheory.intervalIntegral_tendsto_integral hint1 Filter.tendsto_neg_atTop_atBot
        Filter.tendsto_id
  have hev := Filter.eventually_atTop.mp
    (htend.eventually (Ioi_mem_nhds (by norm_num : (9999 : ℝ) < 10 ^ 4)))
  obtain ⟨K0, hK0⟩ := hev
  let K : ℝ := max K0 1
  have hK_pos : 1 ≤ K := le_max_right K0 1
  have hK_int : (9999 : ℝ) < ∫ x in (-K)..K, deriv f x ^ 4 := hK0 K (le_max_left K0 1)
  let g : ℝ → ℝ := fun x => f x * deriv f x ^ 3
  let H : ℝ → ℝ := fun x => f x ^ 4 + deriv f x ^ 4
  have hg_le : ∀ x, |g x| ≤ H x := by
    intro x
    dsimp [g, H]
    rw [abs_mul, abs_pow]
    have h4a : |f x| ^ 4 = f x ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    have h4b : |deriv f x| ^ 4 = deriv f x ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rcases le_total |f x| |deriv f x| with h | h
    · calc |f x| * |deriv f x| ^ 3 ≤ |deriv f x| * |deriv f x| ^ 3 := by gcongr
        _ = deriv f x ^ 4 := by rw [← pow_succ', h4b]
        _ ≤ f x ^ 4 + deriv f x ^ 4 := le_add_of_nonneg_left (by
          have : f x ^ 4 = (f x ^ 2) ^ 2 := by ring
          rw [this]
          positivity)
    · calc |f x| * |deriv f x| ^ 3 ≤ |f x| * |f x| ^ 3 := by gcongr
        _ = f x ^ 4 := by rw [← pow_succ', h4a]
        _ ≤ f x ^ 4 + deriv f x ^ 4 := le_add_of_nonneg_right (by
          have : deriv f x ^ 4 = (deriv f x ^ 2) ^ 2 := by ring
          rw [this]
          positivity)
  have hintH : MeasureTheory.Integrable H MeasureTheory.volume := hint0.add hint1
  have hH_nonneg : ∀ x, 0 ≤ H x := fun x => by
    have h1 : f x ^ 4 = (f x ^ 2) ^ 2 := by ring
    have h2 : deriv f x ^ 4 = (deriv f x ^ 2) ^ 2 := by ring
    dsimp [H]
    rw [h1, h2]
    positivity
  let M : ℝ := (∫ x, H x) + 1
  have hM_nonneg : 0 ≤ M := by
    have hHint_nonneg : 0 ≤ ∫ x, H x := MeasureTheory.integral_nonneg hH_nonneg
    linarith
  have h_top_lt : ∫ x in Set.Ioc K (K + M), H x < (K + M) - K := by
    have hle := MeasureTheory.setIntegral_le_integral (s := Set.Ioc K (K + M)) hintH
      (Filter.Eventually.of_forall hH_nonneg)
    linarith
  obtain ⟨b, hb_mem, hgb⟩ :=
    exists_small_on_Ioc (by linarith) hintH.integrableOn hg_le h_top_lt
  have h_bot_lt : ∫ x in Set.Ioc (-K - M) (-K), H x < (-K) - (-K - M) := by
    have hle := MeasureTheory.setIntegral_le_integral (s := Set.Ioc (-K - M) (-K)) hintH
      (Filter.Eventually.of_forall hH_nonneg)
    linarith
  obtain ⟨a_pt, ha_mem, hga⟩ :=
    exists_small_on_Ioc (by linarith) hintH.integrableOn hg_le h_bot_lt
  have ha_le : a_pt ≤ -K := ha_mem.2
  have hb_ge : K ≤ b := le_of_lt hb_mem.1
  have hab : a_pt ≤ b := by linarith
  have hg_deriv : ∀ x,
      HasDerivAt g (deriv f x ^ 4 + 3 * f x * deriv f x ^ 2 * deriv (deriv f) x) x := by
    intro x
    have h1 := (hd0 x).hasDerivAt
    have h2 := ((hd1 x).hasDerivAt).fun_pow 3
    have h3 := h1.fun_mul h2
    have heq : deriv f x * deriv f x ^ 3 +
        f x * ((3 : ℕ) * deriv f x ^ (3 - 1) * deriv (deriv f) x) =
        deriv f x ^ 4 + 3 * f x * deriv f x ^ 2 * deriv (deriv f) x := by
      norm_num
      ring
    exact heq ▸ h3
  have hcont_gp :
      Continuous (fun x => deriv f x ^ 4 + 3 * f x * deriv f x ^ 2 * deriv (deriv f) x) :=
    (hf1.pow 4).add (((continuous_const.mul hf0).mul (hf1.pow 2)).mul hf2)
  have h_ftc : ∫ x in a_pt..b,
      (deriv f x ^ 4 + 3 * f x * deriv f x ^ 2 * deriv (deriv f) x) = g b - g a_pt :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg_deriv x)
      (hcont_gp.intervalIntegrable a_pt b)
  have h_ptwise : ∀ x : ℝ, (5 / 8 : ℝ) * deriv f x ^ 4 ≤
      (deriv f x ^ 4 + 3 * f x * deriv f x ^ 2 * deriv (deriv f) x) +
        3 * (f x ^ 4 + deriv (deriv f) x ^ 4) := by
    intro x
    nlinarith [sq_nonneg (4 * f x ^ 2 - deriv f x ^ 2),
      sq_nonneg (4 * deriv (deriv f) x ^ 2 - deriv f x ^ 2),
      sq_nonneg (deriv f x * (f x + deriv (deriv f) x))]
  have h_int_mono : (∫ x in a_pt..b, (5 / 8 : ℝ) * deriv f x ^ 4) ≤
      ∫ x in a_pt..b, ((deriv f x ^ 4 + 3 * f x * deriv f x ^ 2 * deriv (deriv f) x) +
        3 * (f x ^ 4 + deriv (deriv f) x ^ 4)) :=
    intervalIntegral.integral_mono hab
      ((continuous_const.mul (hf1.pow 4)).intervalIntegrable a_pt b)
      ((hcont_gp.add (continuous_const.mul ((hf0.pow 4).add (hf2.pow 4)))).intervalIntegrable
        a_pt b)
      h_ptwise
  have h_lhs_lower : (5 / 8 : ℝ) * 9999 ≤ ∫ x in a_pt..b, (5 / 8 : ℝ) * deriv f x ^ 4 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab]
    have hsub : Set.Ioc (-K) K ⊆ Set.Ioc a_pt b := fun x hx =>
      ⟨lt_of_le_of_lt ha_le hx.1, le_trans hx.2 hb_ge⟩
    have h1n : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc a_pt b)] fun x => deriv f x ^ 4 :=
      Filter.Eventually.of_forall (fun x => by
        change 0 ≤ deriv f x ^ 4
        have : deriv f x ^ 4 = (deriv f x ^ 2) ^ 2 := by ring
        rw [this]
        positivity)
    have hm := MeasureTheory.setIntegral_mono_set (s := Set.Ioc (-K) K) hint1.integrableOn h1n
      (Filter.Eventually.of_forall hsub)
    rw [← intervalIntegral.integral_of_le (by linarith : -K ≤ K)] at hm
    linarith
  have hcont02 : Continuous (fun x => 3 * (f x ^ 4 + deriv (deriv f) x ^ 4)) :=
    continuous_const.mul ((hf0.pow 4).add (hf2.pow 4))
  have h_rhs_upper : ∫ x in a_pt..b,
      ((deriv f x ^ 4 + 3 * f x * deriv f x ^ 2 * deriv (deriv f) x) +
        3 * (f x ^ 4 + deriv (deriv f) x ^ 4)) ≤ 8 := by
    rw [intervalIntegral.integral_add (hcont_gp.intervalIntegrable a_pt b)
      (hcont02.intervalIntegrable a_pt b),
      h_ftc, intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab]
    have h02_int : MeasureTheory.Integrable (fun x => f x ^ 4 + deriv (deriv f) x ^ 4)
        MeasureTheory.volume := hint0.add hint2
    have h02_nonneg : ∀ x, 0 ≤ f x ^ 4 + deriv (deriv f) x ^ 4 := fun x => by
      have h1 : f x ^ 4 = (f x ^ 2) ^ 2 := by ring
      have h2 : deriv (deriv f) x ^ 4 = (deriv (deriv f) x ^ 2) ^ 2 := by ring
      rw [h1, h2]
      positivity
    have hle_full := MeasureTheory.setIntegral_le_integral (s := Set.Ioc a_pt b) h02_int
      (Filter.Eventually.of_forall h02_nonneg)
    rw [MeasureTheory.integral_add hint0 hint2, hval0, hval2] at hle_full
    have hga_abs := abs_lt.mp hga
    have hgb_abs := abs_lt.mp hgb
    linarith
  linarith
