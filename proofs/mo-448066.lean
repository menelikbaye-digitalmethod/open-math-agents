import OMAStatements.S_mo_448066
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OMA.P448066

private lemma lintegral_exp_neg_mul_sub (t₀ : ℝ) {α : ℝ} (hα : 0 < α) :
    ∫⁻ t in Ioi t₀, ENNReal.ofReal (Real.exp (-α * (t - t₀))) = ENNReal.ofReal α⁻¹ := by
  let g : ℝ → ℝ := fun t => -α⁻¹ * Real.exp (-α * (t - t₀))
  have hderiv : ∀ t ∈ Ici t₀, HasDerivAt g (Real.exp (-α * (t - t₀))) t := by
    intro t _
    have hlin : HasDerivAt (fun x : ℝ => -α * (x - t₀)) (-α) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).sub_const t₀).const_mul (-α)
    refine (hlin.exp.const_mul (-α⁻¹)).congr_deriv ?_
    have hαne : α ≠ 0 := hα.ne'
    field_simp
  have hpos : ∀ t ∈ Ioi t₀, 0 ≤ Real.exp (-α * (t - t₀)) := fun _ _ => (Real.exp_pos _).le
  have htend : Tendsto g atTop (𝓝 0) := by
    have hsub : Tendsto (fun t : ℝ => t - t₀) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
    have hmul : Tendsto (fun t : ℝ => -α * (t - t₀)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) hsub
    simpa only [g, mul_zero, Function.comp_apply] using
      (Real.tendsto_exp_atBot.comp hmul).const_mul (-α⁻¹)
  have hint : IntegrableOn (fun t => Real.exp (-α * (t - t₀))) (Ioi t₀) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htend
  have heq : ∫ t in Ioi t₀, Real.exp (-α * (t - t₀)) = α⁻¹ := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htend]
    simp [g]
  rw [← heq, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]

end OMA.P448066

theorem OMA.solution : type_of% @OMA.S_mo_448066.main := by
  refine ⟨3, by norm_num, ?_⟩
  intro Ω _ P _ Y n σ K hn hσ hK hpos hmeas hnn htail
  set L : ℝ := 1 + Real.log (n : ℝ)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL1 : 1 ≤ L := by linarith [Real.log_nonneg hn1]
  have hLpos : 0 < L := by linarith
  have h2n : 2 * (n : ℝ) ≤ Real.exp L := by
    rw [show L = 1 + Real.log (n : ℝ) from rfl, Real.exp_add, Real.exp_log (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 : ℝ)]) (by positivity)
  set t₁ : ℝ := σ * Real.sqrt (2 * L)
  set t₂ : ℝ := (2 / 3 : ℝ) * K * L
  set t₀ : ℝ := t₁ + t₂
  have ht₁ : 0 ≤ t₁ := by positivity
  have ht₂ : 0 ≤ t₂ := by positivity
  have ht₀ : 0 ≤ t₀ := add_nonneg ht₁ ht₂
  let g₁ : ℝ → ℝ := fun t => if σ = 0 then 0 else Real.exp (-(Real.sqrt (2 * L) / σ) * (t - t₀))
  let g₂ : ℝ → ℝ := fun t => if K = 0 then 0 else Real.exp (-(3 / (2 * K)) * (t - t₀))
  have htail_bound : ∀ t ∈ Ioi t₀,
      P {ω | t ≤ Y ω} ≤ ENNReal.ofReal (g₁ t) + ENNReal.ofReal (g₂ t) := by
    intro t ht
    have ht_gt : t₀ < t := ht
    have ht_pos : 0 < t := lt_of_le_of_lt ht₀ ht_gt
    have hP : P {ω | t ≤ Y ω} ≤
        ENNReal.ofReal (2 * (n : ℝ) * Real.exp (-(t ^ 2) / (σ ^ 2 + K * t / 3))) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal (htail t ht_pos.le)
    refine hP.trans ?_
    rcases le_or_gt (K * t / 3) (σ ^ 2) with h1 | h2
    · have hσne : σ ≠ 0 := by
        intro h0
        rcases hpos with hσp | hKp
        · linarith
        · rw [h0] at h1
          have : 0 < K * t / 3 := by positivity
          linarith
      have hσp : 0 < σ := lt_of_le_of_ne hσ hσne.symm
      have hden_pos : 0 < σ ^ 2 + K * t / 3 := by positivity
      have hden_le : σ ^ 2 + K * t / 3 ≤ 2 * σ ^ 2 := by linarith
      have hfrac1 : t ^ 2 / (2 * σ ^ 2) ≤ t ^ 2 / (σ ^ 2 + K * t / 3) :=
        div_le_div_of_nonneg_left (sq_nonneg t) hden_pos hden_le
      have hfrac2 : L + (Real.sqrt (2 * L) / σ) * (t - t₀) ≤ t ^ 2 / (2 * σ ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have hsq : Real.sqrt (2 * L) ^ 2 = 2 * L := Real.sq_sqrt (by positivity)
        have hmul : (L + (Real.sqrt (2 * L) / σ) * (t - t₀)) * (2 * σ ^ 2) =
            t₁ ^ 2 + 2 * t₁ * (t - t₀) := by
          dsimp only [t₁]
          have : (σ * Real.sqrt (2 * L)) ^ 2 = σ ^ 2 * (2 * L) := by
            rw [mul_pow, hsq]
          rw [this]
          field_simp [hσne]
        rw [hmul]
        nlinarith [sq_nonneg (t - t₁)]
      have hexp_le :
          2 * (n : ℝ) * Real.exp (-(t ^ 2) / (σ ^ 2 + K * t / 3)) ≤ g₁ t := by
        have harg : -(t ^ 2) / (σ ^ 2 + K * t / 3) ≤ -L + -(Real.sqrt (2 * L) / σ) * (t - t₀) := by
          rw [neg_div]
          linarith [hfrac1, hfrac2]
        calc
          2 * (n : ℝ) * Real.exp (-(t ^ 2) / (σ ^ 2 + K * t / 3))
              ≤ Real.exp L * Real.exp (-L + -(Real.sqrt (2 * L) / σ) * (t - t₀)) := by
            exact mul_le_mul h2n (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le (Real.exp_pos _).le
          _ = Real.exp (-(Real.sqrt (2 * L) / σ) * (t - t₀)) := by
            rw [← Real.exp_add]; congr 1; ring
          _ = g₁ t := by simp [g₁, hσne]
      exact (ENNReal.ofReal_le_ofReal hexp_le).trans le_self_add
    · have hKne : K ≠ 0 := by
        intro h0
        rw [h0, zero_mul, zero_div] at h2
        linarith [sq_nonneg σ]
      have hKp : 0 < K := lt_of_le_of_ne hK hKne.symm
      have hden_pos : 0 < σ ^ 2 + K * t / 3 := by positivity
      have hden_le : σ ^ 2 + K * t / 3 ≤ 2 * (K * t / 3) := by linarith
      have hfrac1 : 3 * t / (2 * K) ≤ t ^ 2 / (σ ^ 2 + K * t / 3) := by
        have hrewrite : 3 * t / (2 * K) = t ^ 2 / (2 * (K * t / 3)) := by
          field_simp [hKne, ht_pos.ne']
        rw [hrewrite]
        exact div_le_div_of_nonneg_left (sq_nonneg t) hden_pos hden_le
      have hfrac2 : L + (3 / (2 * K)) * (t - t₀) ≤ 3 * t / (2 * K) := by
        rw [le_div_iff₀ (by positivity)]
        have hmul : (L + (3 / (2 * K)) * (t - t₀)) * (2 * K) = 3 * t₂ + 3 * (t - t₀) := by
          dsimp only [t₂]
          field_simp [hKne]
        rw [hmul]
        linarith
      have hexp_le :
          2 * (n : ℝ) * Real.exp (-(t ^ 2) / (σ ^ 2 + K * t / 3)) ≤ g₂ t := by
        have harg : -(t ^ 2) / (σ ^ 2 + K * t / 3) ≤ -L + -(3 / (2 * K)) * (t - t₀) := by
          rw [neg_div]
          linarith [hfrac1, hfrac2]
        calc
          2 * (n : ℝ) * Real.exp (-(t ^ 2) / (σ ^ 2 + K * t / 3))
              ≤ Real.exp L * Real.exp (-L + -(3 / (2 * K)) * (t - t₀)) := by
            exact mul_le_mul h2n (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le (Real.exp_pos _).le
          _ = Real.exp (-(3 / (2 * K)) * (t - t₀)) := by
            rw [← Real.exp_add]; congr 1; ring
          _ = g₂ t := by simp [g₂, hKne]
      exact (ENNReal.ofReal_le_ofReal hexp_le).trans le_add_self
  have hg₁_int : ∫⁻ t in Ioi t₀, ENNReal.ofReal (g₁ t) = ENNReal.ofReal (σ / Real.sqrt (2 * L)) := by
    by_cases hσ0 : σ = 0
    · simp [g₁, hσ0]
    · have hσp : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
      have hα : 0 < Real.sqrt (2 * L) / σ := by positivity
      simpa [g₁, hσ0, inv_div] using OMA.P448066.lintegral_exp_neg_mul_sub t₀ hα
  have hg₂_int : ∫⁻ t in Ioi t₀, ENNReal.ofReal (g₂ t) = ENNReal.ofReal ((2 / 3 : ℝ) * K) := by
    by_cases hK0 : K = 0
    · simp [g₂, hK0]
    · have hKp : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
      have hα : 0 < 3 / (2 * K) := by positivity
      have hinv : (3 / (2 * K))⁻¹ = (2 / 3 : ℝ) * K := by field_simp [hK0]
      simpa [g₂, hK0, hinv] using OMA.P448066.lintegral_exp_neg_mul_sub t₀ hα
  have hg₁_meas : Measurable fun t => ENNReal.ofReal (g₁ t) := by
    unfold g₁
    split_ifs <;> fun_prop
  set R : ℝ := t₀ + σ / Real.sqrt (2 * L) + (2 / 3 : ℝ) * K
  have hR_nn : 0 ≤ R := by positivity
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P ≤ ENNReal.ofReal R := by
    rw [lintegral_eq_lintegral_meas_le P hnn hmeas, ← Ioc_union_Ioi_eq_Ioi ht₀,
      lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    have hpart1 : ∫⁻ t in Ioc 0 t₀, P {ω | t ≤ Y ω} ≤ ENNReal.ofReal t₀ := by
      calc
        ∫⁻ t in Ioc 0 t₀, P {ω | t ≤ Y ω} ≤ ∫⁻ _ in Ioc 0 t₀, (1 : ℝ≥0∞) :=
          setLIntegral_mono' measurableSet_Ioc fun _ _ => prob_le_one
        _ = ENNReal.ofReal t₀ := by simp [Real.volume_Ioc]
    have hpart2 :
        ∫⁻ t in Ioi t₀, P {ω | t ≤ Y ω} ≤
          ENNReal.ofReal (σ / Real.sqrt (2 * L)) + ENNReal.ofReal ((2 / 3 : ℝ) * K) := by
      calc
        ∫⁻ t in Ioi t₀, P {ω | t ≤ Y ω}
            ≤ ∫⁻ t in Ioi t₀, (ENNReal.ofReal (g₁ t) + ENNReal.ofReal (g₂ t)) :=
          setLIntegral_mono' measurableSet_Ioi htail_bound
        _ = (∫⁻ t in Ioi t₀, ENNReal.ofReal (g₁ t)) + ∫⁻ t in Ioi t₀, ENNReal.ofReal (g₂ t) :=
          lintegral_add_left hg₁_meas _
        _ = ENNReal.ofReal (σ / Real.sqrt (2 * L)) + ENNReal.ofReal ((2 / 3 : ℝ) * K) := by
          rw [hg₁_int, hg₂_int]
    calc
      (∫⁻ t in Ioc 0 t₀, P {ω | t ≤ Y ω}) + ∫⁻ t in Ioi t₀, P {ω | t ≤ Y ω}
          ≤ ENNReal.ofReal t₀ +
              (ENNReal.ofReal (σ / Real.sqrt (2 * L)) + ENNReal.ofReal ((2 / 3 : ℝ) * K)) :=
        add_le_add hpart1 hpart2
      _ = ENNReal.ofReal R := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add ht₀ (by positivity)]
        congr 1
        dsimp only [R]
        ring
  have hInt : Integrable Y P := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ ω, ‖Y ω‖ₑ ∂P) = ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hnn] with ω hω
      rw [Real.enorm_eq_ofReal hω]
    rw [heq]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  have hInt_le_R : ∫ ω, Y ω ∂P ≤ R := by
    rw [← ENNReal.ofReal_le_ofReal_iff hR_nn, ofReal_integral_eq_lintegral_ofReal hInt hnn]
    exact hlint_le
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hsqrtL1 : 1 ≤ Real.sqrt L := by
    rw [Real.le_sqrt (by norm_num) hLpos.le]
    linarith
  have hsqrt2L1 : 1 ≤ Real.sqrt (2 * L) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have hσ1 : t₁ ≤ 2 * σ * Real.sqrt L := by
    dsimp only [t₁]
    rw [Real.sqrt_mul (by norm_num)]
    calc
      σ * (Real.sqrt 2 * Real.sqrt L) ≤ σ * (2 * Real.sqrt L) := by gcongr
      _ = 2 * σ * Real.sqrt L := by ring
  have hσ2 : σ / Real.sqrt (2 * L) ≤ σ * Real.sqrt L := by
    have hdiv : σ / Real.sqrt (2 * L) ≤ σ := div_le_self hσ hsqrt2L1
    nlinarith
  have hKbound : t₂ + (2 / 3 : ℝ) * K ≤ 3 * (K * L) := by
    dsimp only [t₂]
    nlinarith
  dsimp only [R, t₀] at hInt_le_R
  linarith [hInt_le_R, hσ1, hσ2, hKbound]
