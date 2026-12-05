import OMAStatements.S_mo_382918

namespace MO382918

open MeasureTheory Metric Set Filter OMA.S_mo_382918
open scoped ENNReal NNReal Real

section Elementary

private noncomputable def cLog3 : ℝ := max 27 (3 * (Real.log 3) ^ 3)

private lemma cLog3_pos : 0 < cLog3 := by
  unfold cLog3
  exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)

private lemma abs_log_mul_cube_le {r : ℝ} (hr : 0 < r) (hr3 : r ≤ 3) :
    r * |Real.log r| ^ 3 ≤ cLog3 := by
  unfold cLog3
  by_cases h1 : 1 ≤ r
  · have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg h1
    have hlog_le : Real.log r ≤ Real.log 3 := Real.log_le_log hr hr3
    have habs : |Real.log r| ^ 3 ≤ (Real.log 3) ^ 3 := by
      rw [abs_of_nonneg hlog_nn]
      exact pow_le_pow_left₀ hlog_nn hlog_le 3
    calc r * |Real.log r| ^ 3 ≤ 3 * (Real.log 3) ^ 3 :=
          mul_le_mul hr3 habs (by positivity) (by positivity)
      _ ≤ max 27 (3 * (Real.log 3) ^ 3) := le_max_right _ _
  · push Not at h1
    have hlog_np : Real.log r ≤ 0 := Real.log_nonpos hr.le h1.le
    set t : ℝ := r ^ (-(1 : ℝ) / 3)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hr _
    have hlog_eq : -Real.log r = 3 * Real.log t := by
      dsimp [t]
      rw [Real.log_rpow hr]
      ring
    have hle_t : -Real.log r ≤ 3 * t := by
      rw [hlog_eq]
      have hlogt := Real.log_le_sub_one_of_pos ht_pos
      linarith
    have ht3 : t ^ 3 = r⁻¹ := by
      dsimp [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      norm_num
      exact Real.rpow_neg_one r
    have hcube : |Real.log r| ^ 3 ≤ 27 * r⁻¹ := by
      rw [abs_of_nonpos hlog_np]
      calc (-Real.log r) ^ 3 ≤ (3 * t) ^ 3 :=
            pow_le_pow_left₀ (neg_nonneg.mpr hlog_np) hle_t 3
        _ = 27 * t ^ 3 := by ring
        _ = 27 * r⁻¹ := by rw [ht3]
    calc r * |Real.log r| ^ 3 ≤ r * (27 * r⁻¹) :=
          mul_le_mul_of_nonneg_left hcube hr.le
      _ = 27 := by field_simp [hr.ne']
      _ ≤ max 27 (3 * (Real.log 3) ^ 3) := le_max_left _ _

private lemma abs_log_div_le_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log (a / b)| ≤ |a - b| / min a b := by
  have h1 : Real.log (a / b) ≤ (a - b) / b := by
    have := Real.log_le_sub_one_of_pos (div_pos ha hb)
    have heq : a / b - 1 = (a - b) / b := by field_simp [hb.ne']
    linarith
  have h2 : -Real.log (a / b) ≤ (b - a) / a := by
    rw [← Real.log_inv, inv_div]
    have := Real.log_le_sub_one_of_pos (div_pos hb ha)
    have heq : b / a - 1 = (b - a) / a := by field_simp [ha.ne']
    linarith
  rw [abs_le]
  constructor
  · have hmin : (b - a) / a ≤ |a - b| / min a b := by
      rcases le_total (b - a) 0 with hba | hba
      · exact le_trans (div_nonpos_of_nonpos_of_nonneg hba ha.le) (by positivity)
      · have hle : b - a ≤ |a - b| := by
          rw [abs_sub_comm, abs_of_nonneg hba]
        exact div_le_div₀ (by positivity) hle (lt_min ha hb) (min_le_left a b)
    linarith
  · refine h1.trans ?_
    rcases le_total (a - b) 0 with hab | hab
    · exact le_trans (div_nonpos_of_nonpos_of_nonneg hab hb.le) (by positivity)
    · have hle : a - b ≤ |a - b| := by rw [abs_of_nonneg hab]
      exact div_le_div₀ (by positivity) hle (lt_min ha hb) (min_le_right a b)

private lemma add_cube_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ 3 ≤ 4 * (u ^ 3 + v ^ 3) := by
  nlinarith [sq_nonneg (u - v)]

end Elementary

section KernelBounds

private lemma integrableOn_ball_three_log :
    IntegrableOn (fun ζ : ℂ => |Real.log ‖ζ‖| ^ 3) (ball (0 : ℂ) 3) volume ∧
      ∫ ζ in ball (0 : ℂ) 3, |Real.log ‖ζ‖| ^ 3 ≤ 6 * Real.pi * cLog3 := by
  let f0 : ℂ → ℝ := (ball (0 : ℂ) 3).indicator (fun ζ => |Real.log ‖ζ‖| ^ 3)
  have hf0_meas : AEStronglyMeasurable f0 volume := by
    refine StronglyMeasurable.aestronglyMeasurable ?_
    refine (Measurable.indicator ?_ measurableSet_ball).stronglyMeasurable
    exact (Real.measurable_log.comp continuous_norm.measurable).abs.pow_const 3
  have hf0_lint_le : ∫⁻ ζ, ENNReal.ofReal (f0 ζ) ≤
      ENNReal.ofReal (6 * Real.pi * cLog3) := by
    rw [← Complex.lintegral_comp_polarCoord_symm]
    have hrect : ∀ p ∈ Complex.polarCoord.target,
        ENNReal.ofReal p.1 • ENNReal.ofReal (f0 (Complex.polarCoord.symm p)) ≤
          (Ioo (0 : ℝ) 3 ×ˢ Ioo (-Real.pi) Real.pi).indicator
            (fun _ => ENNReal.ofReal cLog3) p := by
      intro p hp
      rw [Complex.polarCoord_target, mem_prod, mem_Ioi, mem_Ioo] at hp
      have hp1 : 0 < p.1 := hp.1
      have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
      dsimp [f0]
      by_cases hlt : p.1 < 3
      · have hmem_ball : Complex.polarCoord.symm p ∈ ball (0 : ℂ) 3 := by
          rw [mem_ball_zero_iff, hnorm]; exact hlt
        have hmem_rect : p ∈ Ioo (0 : ℝ) 3 ×ˢ Ioo (-Real.pi) Real.pi :=
          ⟨⟨hp1, hlt⟩, hp.2⟩
        rw [indicator_of_mem hmem_ball, indicator_of_mem hmem_rect, hnorm,
          ← ENNReal.ofReal_mul hp1.le]
        exact ENNReal.ofReal_le_ofReal (abs_log_mul_cube_le hp1 hlt.le)
      · have hnot_ball : Complex.polarCoord.symm p ∉ ball (0 : ℂ) 3 := by
          rw [mem_ball_zero_iff, hnorm]; exact hlt
        rw [indicator_of_notMem hnot_ball, ENNReal.ofReal_zero, mul_zero]
        exact zero_le
    calc ∫⁻ p in Complex.polarCoord.target,
            ENNReal.ofReal p.1 • ENNReal.ofReal (f0 (Complex.polarCoord.symm p))
        ≤ ∫⁻ p in Complex.polarCoord.target,
            (Ioo (0 : ℝ) 3 ×ˢ Ioo (-Real.pi) Real.pi).indicator
              (fun _ => ENNReal.ofReal cLog3) p :=
          setLIntegral_mono' Complex.polarCoord.open_target.measurableSet hrect
      _ ≤ ∫⁻ p, (Ioo (0 : ℝ) 3 ×ˢ Ioo (-Real.pi) Real.pi).indicator
              (fun _ => ENNReal.ofReal cLog3) p :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal cLog3 * volume (Ioo (0 : ℝ) 3 ×ˢ Ioo (-Real.pi) Real.pi) := by
          rw [lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), setLIntegral_const]
      _ = ENNReal.ofReal (6 * Real.pi * cLog3) := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul cLog3_pos.le]
          congr 1
          ring
  have hf0_fin : HasFiniteIntegral f0 volume := by
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt hf0_lint_le ENNReal.ofReal_lt_top)
    refine lintegral_mono fun ζ => ?_
    have hf0_nn : 0 ≤ f0 ζ := indicator_nonneg (fun _ _ => by positivity) _
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hf0_nn]
  have hf0_int : Integrable f0 volume := ⟨hf0_meas, hf0_fin⟩
  refine ⟨(integrable_indicator_iff measurableSet_ball).mp hf0_int, ?_⟩
  rw [← integral_indicator measurableSet_ball]
  change ∫ ζ, f0 ζ ≤ 6 * Real.pi * cLog3
  have hf0_nn : 0 ≤ f0 := indicator_nonneg (fun _ _ => by positivity)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0_nn) hf0_meas]
  calc (∫⁻ ζ, ENNReal.ofReal (f0 ζ)).toReal
      ≤ (ENNReal.ofReal (6 * Real.pi * cLog3)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hf0_lint_le
    _ = 6 * Real.pi * cLog3 := ENNReal.toReal_ofReal (mul_nonneg (by positivity) cLog3_pos.le)

private lemma integrableOn_ball_scaled_log (c : ℂ) {R h : ℝ} (hR : R ≤ 3) (hh : 0 < h) :
    IntegrableOn (fun w : ℂ => |Real.log (‖c - w‖ / h)| ^ 3) (ball c (R * h)) volume ∧
      ∫ w in ball c (R * h), |Real.log (‖c - w‖ / h)| ^ 3 ≤
        (6 * Real.pi * cLog3) * h ^ 2 := by
  have hbase_int : IntegrableOn (fun ζ : ℂ => |Real.log ‖ζ‖| ^ 3) (ball (0 : ℂ) R) volume :=
    integrableOn_ball_three_log.1.mono_set (Metric.ball_subset_ball hR)
  have hbase_le : ∫ ζ in ball (0 : ℂ) R, |Real.log ‖ζ‖| ^ 3 ≤ 6 * Real.pi * cLog3 := by
    refine le_trans ?_ integrableOn_ball_three_log.2
    exact setIntegral_mono_set integrableOn_ball_three_log.1
      (Eventually.of_forall fun _ => by positivity)
      (LE.le.eventuallyLE (Metric.ball_subset_ball hR))
  let φ : ℂ → ℝ := (ball (0 : ℂ) R).indicator (fun ζ => |Real.log ‖ζ‖| ^ 3)
  have hφ_int : Integrable φ volume := (integrable_indicator_iff measurableSet_ball).mpr hbase_int
  let ψ : ℂ → ℝ := (ball (0 : ℂ) (R * h)).indicator (fun y => |Real.log (‖y‖ / h)| ^ 3)
  have hψ_eq : ψ = fun y : ℂ => φ (h⁻¹ • y) := by
    ext y
    dsimp [ψ, φ]
    have hnorm : ‖h⁻¹ • y‖ = ‖y‖ / h := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), inv_mul_eq_div]
    have hmem : y ∈ ball (0 : ℂ) (R * h) ↔ h⁻¹ • y ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, mem_ball_zero_iff, hnorm, div_lt_iff₀ hh]
    change _ = (ball (0 : ℂ) R).indicator (fun ζ => |Real.log ‖ζ‖| ^ 3) (h⁻¹ • y)
    by_cases hy : y ∈ ball (0 : ℂ) (R * h)
    · rw [indicator_of_mem hy, indicator_of_mem (hmem.mp hy), hnorm]
    · rw [indicator_of_notMem hy, indicator_of_notMem (mt hmem.mpr hy)]
  have hψ_int : Integrable ψ volume := by
    rw [hψ_eq]
    exact hφ_int.comp_smul (inv_ne_zero hh.ne')
  have hψ_val : ∫ y, ψ y ≤ (6 * Real.pi * cLog3) * h ^ 2 := by
    rw [hψ_eq, Measure.integral_comp_inv_smul_of_nonneg volume φ hh.le,
      Complex.finrank_real_complex, smul_eq_mul, integral_indicator measurableSet_ball]
    calc h ^ 2 * ∫ ζ in ball (0 : ℂ) R, |Real.log ‖ζ‖| ^ 3
        ≤ h ^ 2 * (6 * Real.pi * cLog3) :=
          mul_le_mul_of_nonneg_left hbase_le (sq_nonneg h)
      _ = (6 * Real.pi * cLog3) * h ^ 2 := mul_comm _ _
  let χ : ℂ → ℝ := (ball c (R * h)).indicator (fun w => |Real.log (‖c - w‖ / h)| ^ 3)
  have hχ_eq : χ = fun w : ℂ => ψ (w - c) := by
    ext w
    dsimp [χ, ψ]
    have hmem : w ∈ ball c (R * h) ↔ w - c ∈ ball (0 : ℂ) (R * h) := by
      rw [mem_ball, mem_ball_zero_iff, dist_eq_norm]
    by_cases hw : w ∈ ball c (R * h)
    · rw [indicator_of_mem hw, indicator_of_mem (hmem.mp hw), norm_sub_rev]
    · rw [indicator_of_notMem hw, indicator_of_notMem (mt hmem.mpr hw)]
  have hχ_int : Integrable χ volume := by
    rw [hχ_eq]
    exact hψ_int.comp_sub_right c
  refine ⟨(integrable_indicator_iff measurableSet_ball).mp hχ_int, ?_⟩
  rw [← integral_indicator measurableSet_ball]
  change ∫ w, χ w ≤ (6 * Real.pi * cLog3) * h ^ 2
  rw [hχ_eq, integral_sub_right_eq_self ψ c]
  exact hψ_val

private lemma integrable_outer_tail {h : ℝ} (hh : 0 < h) :
    Integrable (fun w : ℂ => if 2 * h ≤ ‖w‖ then (2 * h / ‖w‖) ^ 3 else 0) volume ∧
      ∫ w : ℂ, (if 2 * h ≤ ‖w‖ then (2 * h / ‖w‖) ^ 3 else 0) = 8 * Real.pi * h ^ 2 := by
  let G : ℂ → ℝ := fun w => if 2 * h ≤ ‖w‖ then (2 * h / ‖w‖) ^ 3 else 0
  have hG_nn : ∀ w, 0 ≤ G w := fun w => by
    dsimp [G]; split_ifs <;> positivity
  have hG_meas : AEStronglyMeasurable G volume := by
    refine StronglyMeasurable.aestronglyMeasurable ?_
    refine Measurable.stronglyMeasurable ?_
    refine Measurable.ite (measurableSet_le measurable_const continuous_norm.measurable) ?_ measurable_const
    exact (measurable_const.div continuous_norm.measurable).pow_const 3
  let gR : ℝ → ℝ := (Ici (2 * h)).indicator (fun r => 8 * h ^ 3 * r ^ (-2 : ℝ))
  let gT : ℝ → ℝ := fun _ => (1 : ℝ)
  have hgR_int_univ : Integrable gR volume := by
    have hpow : IntegrableOn (fun r : ℝ => 8 * h ^ 3 * r ^ (-2 : ℝ)) (Ioi (2 * h)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by positivity : 0 < 2 * h)).const_mul _
    have hpow_ici : IntegrableOn (fun r : ℝ => 8 * h ^ 3 * r ^ (-2 : ℝ)) (Ici (2 * h)) volume :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr hpow
    exact (integrable_indicator_iff measurableSet_Ici).mpr hpow_ici
  have hgR_int : IntegrableOn gR (Ioi (0 : ℝ)) volume := hgR_int_univ.integrableOn
  have hgT_int : IntegrableOn gT (Ioo (-Real.pi) Real.pi) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ => gR p.1 * gT p.2) Complex.polarCoord.target volume := by
    rw [Complex.polarCoord_target, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hgR_int.smul_prod hgT_int
  have hpolar_eq : ∀ p ∈ Complex.polarCoord.target,
      p.1 * G (Complex.polarCoord.symm p) = gR p.1 * gT p.2 := by
    intro p hp
    rw [Complex.polarCoord_target, mem_prod, mem_Ioi, mem_Ioo] at hp
    have hp1 : 0 < p.1 := hp.1
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
    dsimp [G, gR, gT]
    rw [hnorm, mul_one]
    by_cases hle : 2 * h ≤ p.1
    · rw [if_pos hle, indicator_of_mem (mem_Ici.mpr hle)]
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp1.le, Real.rpow_natCast]
      field_simp [hp1.ne']
      ring
    · rw [if_neg hle, indicator_of_notMem (mem_Ici.not.mpr hle), mul_zero]
  have hpolar_int : IntegrableOn (fun p : ℝ × ℝ => p.1 * G (Complex.polarCoord.symm p))
      Complex.polarCoord.target volume :=
    hprod_int.congr_fun (fun p hp => (hpolar_eq p hp).symm) Complex.polarCoord.open_target.measurableSet
  have hG_fin : HasFiniteIntegral G volume := by
    change ∫⁻ w, ‖G w‖ₑ < ⊤
    have hl_eq : ∫⁻ w, ‖G w‖ₑ =
        ∫⁻ p in Complex.polarCoord.target, ‖p.1 * G (Complex.polarCoord.symm p)‖ₑ := by
      have h1 : (fun w => ‖G w‖ₑ) = fun w => ENNReal.ofReal (G w) := by
        ext w; rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hG_nn w)]
      rw [h1, ← Complex.lintegral_comp_polarCoord_symm]
      refine setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet (fun p hp => ?_)
      change p ∈ Complex.polarCoord.target at hp
      rw [Complex.polarCoord_target, mem_prod, mem_Ioi] at hp
      have hprod_nn : 0 ≤ p.1 * G (Complex.polarCoord.symm p) :=
        mul_nonneg hp.1.le (hG_nn _)
      rw [smul_eq_mul, ← ENNReal.ofReal_mul hp.1.le, Real.enorm_eq_ofReal_abs,
        abs_of_nonneg hprod_nn]
    rw [hl_eq]
    exact hpolar_int.hasFiniteIntegral
  have hG_int : Integrable G volume := ⟨hG_meas, hG_fin⟩
  refine ⟨hG_int, ?_⟩
  rw [← Complex.integral_comp_polarCoord_symm]
  have heq_set : ∫ p in polarCoord.target, p.1 • G (Complex.polarCoord.symm p) =
      ∫ p in Complex.polarCoord.target, gR p.1 * gT p.2 := by
    refine setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet (fun p hp => ?_)
    simpa [smul_eq_mul] using hpolar_eq p hp
  rw [heq_set, Complex.polarCoord_target, Measure.volume_eq_prod, setIntegral_prod_mul]
  have hR_val : ∫ x in Ioi (0 : ℝ), gR x = 4 * h ^ 2 := by
    have hsub : Ici (2 * h) ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le (mul_pos zero_lt_two hh) hx
    rw [show (∫ x in Ioi (0 : ℝ), gR x) = ∫ x in Ici (2 * h), 8 * h ^ 3 * x ^ (-2 : ℝ) from by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ici]
      congr 1; ext x
      by_cases hx : x ∈ Ici (2 * h)
      · rw [indicator_of_mem hx, indicator_of_mem (hsub hx)]
        dsimp [gR]
        rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        by_cases hx0 : x ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem hx0]; dsimp [gR]; rw [indicator_of_notMem hx]
        · rw [indicator_of_notMem hx0]]
    rw [integral_Ici_eq_integral_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by positivity : 0 < 2 * h)]
    have hneg : -(2 * h) ^ (-2 + 1 : ℝ) / (-2 + 1 : ℝ) = (2 * h)⁻¹ := by
      rw [show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      ring
    rw [hneg]
    field_simp [hh.ne']
    ring
  have hT_val : ∫ y in Ioo (-Real.pi) Real.pi, gT y = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo]
    simp [Real.pi_pos.le]
    ring
  rw [hR_val, hT_val]
  ring

private noncomputable def cTermA : ℝ := 48 * Real.pi * cLog3 + 8 * Real.pi

private lemma cTermA_pos : 0 < cTermA := by
  unfold cTermA
  have := cLog3_pos
  have := Real.pi_pos
  positivity

private noncomputable def kernelDiff (a b w : ℂ) : ℝ :=
  Real.log (‖a - w‖ / ‖b - w‖)

private lemma measurable_kernelDiff (a b : ℂ) : Measurable (kernelDiff a b) :=
  Real.measurable_log.comp
    ((continuous_const.sub continuous_id).norm.measurable.div
      (continuous_const.sub continuous_id).norm.measurable)

private lemma kernelDiff_memLp_and_bound (a b : ℂ) :
    MemLp (kernelDiff a b) (ENNReal.ofReal 3) volume ∧
      ∫ w : ℂ, ‖kernelDiff a b w‖ ^ (3 : ℝ) ≤ cTermA * ‖a - b‖ ^ 2 := by
  have hmeas : AEStronglyMeasurable (kernelDiff a b) volume :=
    (measurable_kernelDiff a b).stronglyMeasurable.aestronglyMeasurable
  by_cases hab : a = b
  · subst hab
    have hzero : kernelDiff a a = 0 := by
      ext w
      dsimp [kernelDiff]
      by_cases hw : ‖a - w‖ = 0
      · simp [hw]
      · simp [div_self hw]
    rw [hzero]
    exact ⟨MemLp.zero, by simp⟩
  have hh : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  set h := ‖a - b‖
  have hnear1 := integrableOn_ball_scaled_log a (by norm_num : (2 : ℝ) ≤ 3) hh
  have hnear2_full := integrableOn_ball_scaled_log b (by norm_num : (3 : ℝ) ≤ 3) hh
  have hsub_ball : ball a (2 * h) ⊆ ball b (3 * h) := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw ⊢
    calc ‖w - b‖ = ‖(w - a) + (a - b)‖ := by ring_nf
      _ ≤ ‖w - a‖ + ‖a - b‖ := norm_add_le _ _
      _ < 2 * h + h := by linarith
      _ = 3 * h := by ring
  have hnear2 : IntegrableOn (fun w : ℂ => |Real.log (‖b - w‖ / h)| ^ 3) (ball a (2 * h)) volume ∧
      ∫ w in ball a (2 * h), |Real.log (‖b - w‖ / h)| ^ 3 ≤ (6 * Real.pi * cLog3) * h ^ 2 := by
    refine ⟨hnear2_full.1.mono_set hsub_ball, le_trans ?_ hnear2_full.2⟩
    exact setIntegral_mono_set hnear2_full.1 (Eventually.of_forall fun _ => by positivity)
      (LE.le.eventuallyLE hsub_ball)
  have hdom_near_int : IntegrableOn
      (fun w : ℂ => 4 * (|Real.log (‖a - w‖ / h)| ^ 3 + |Real.log (‖b - w‖ / h)| ^ 3))
      (ball a (2 * h)) volume :=
    (hnear1.1.add hnear2.1).const_mul 4
  have hnear_ae : ∀ᵐ w ∂(volume.restrict (ball a (2 * h))),
      ‖kernelDiff a b w‖ ^ (3 : ℝ) ≤
        4 * (|Real.log (‖a - w‖ / h)| ^ 3 + |Real.log (‖b - w‖ / h)| ^ 3) := by
    have hne_a : ∀ᵐ w : ℂ ∂volume, w ≠ a := by
      rw [ae_iff]; simp
    have hne_b : ∀ᵐ w : ℂ ∂volume, w ≠ b := by
      rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hne_a, ae_restrict_of_ae hne_b] with w hwa hwb
    have ha_pos : 0 < ‖a - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwa.symm)
    have hb_pos : 0 < ‖b - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwb.symm)
    have hkd : kernelDiff a b w = Real.log (‖a - w‖ / h) - Real.log (‖b - w‖ / h) := by
      dsimp [kernelDiff]
      rw [← Real.log_div (div_pos ha_pos hh).ne' (div_pos hb_pos hh).ne']
      congr 1
      field_simp [hh.ne']
    have habs : |kernelDiff a b w| ≤ |Real.log (‖a - w‖ / h)| + |Real.log (‖b - w‖ / h)| := by
      rw [hkd]; exact abs_sub _ _
    rw [Real.norm_eq_abs, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc |kernelDiff a b w| ^ 3
        ≤ (|Real.log (‖a - w‖ / h)| + |Real.log (‖b - w‖ / h)|) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 3
      _ ≤ 4 * (|Real.log (‖a - w‖ / h)| ^ 3 + |Real.log (‖b - w‖ / h)| ^ 3) :=
          add_cube_le (abs_nonneg _) (abs_nonneg _)
  have hcube_meas_kd : AEStronglyMeasurable (fun w : ℂ => ‖kernelDiff a b w‖ ^ (3 : ℝ)) volume :=
    ((measurable_kernelDiff a b).norm.pow_const 3).aestronglyMeasurable
  have hnear_int : IntegrableOn (fun w : ℂ => ‖kernelDiff a b w‖ ^ (3 : ℝ))
      (ball a (2 * h)) volume := by
    refine hdom_near_int.mono' hcube_meas_kd.restrict ?_
    filter_upwards [hnear_ae] with w hw
    rw [Real.norm_of_nonneg (by positivity)]
    exact hw
  have hnear_le : ∫ w in ball a (2 * h), ‖kernelDiff a b w‖ ^ (3 : ℝ) ≤
      (48 * Real.pi * cLog3) * h ^ 2 := by
    calc ∫ w in ball a (2 * h), ‖kernelDiff a b w‖ ^ (3 : ℝ)
        ≤ ∫ w in ball a (2 * h),
            4 * (|Real.log (‖a - w‖ / h)| ^ 3 + |Real.log (‖b - w‖ / h)| ^ 3) :=
          integral_mono_ae hnear_int hdom_near_int hnear_ae
      _ = 4 * ((∫ w in ball a (2 * h), |Real.log (‖a - w‖ / h)| ^ 3) +
            (∫ w in ball a (2 * h), |Real.log (‖b - w‖ / h)| ^ 3)) := by
          rw [integral_const_mul, integral_add hnear1.1 hnear2.1]
      _ ≤ 4 * ((6 * Real.pi * cLog3) * h ^ 2 + (6 * Real.pi * cLog3) * h ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hnear1.2 hnear2.2) (by norm_num)
      _ = (48 * Real.pi * cLog3) * h ^ 2 := by ring
  let G : ℂ → ℝ := fun w => if 2 * h ≤ ‖w‖ then (2 * h / ‖w‖) ^ 3 else 0
  have houter_base := integrable_outer_tail hh
  let G_shift : ℂ → ℝ := fun w => G (w - a)
  have hGshift_int : Integrable G_shift volume :=
    houter_base.1.comp_sub_right a
  have hGshift_val : ∫ w, G_shift w = 8 * Real.pi * h ^ 2 := by
    change ∫ w, G (w - a) = _
    rw [integral_sub_right_eq_self G a]
    exact houter_base.2
  have hfar_ae : ∀ᵐ w ∂(volume.restrict (ball a (2 * h))ᶜ),
      ‖kernelDiff a b w‖ ^ (3 : ℝ) ≤ G_shift w := by
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with w hw
    rw [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hw
    have ha_pos : 0 < ‖a - w‖ := lt_of_lt_of_le (by positivity) hw
    have hdiff_norm : |‖a - w‖ - ‖b - w‖| ≤ h := by
      calc |‖a - w‖ - ‖b - w‖| ≤ ‖(a - w) - (b - w)‖ := abs_norm_sub_norm_le _ _
        _ = ‖a - b‖ := by ring_nf
    have hb_ge : ‖a - w‖ / 2 ≤ ‖b - w‖ := by
      have := (abs_le.mp hdiff_norm).2
      linarith
    have hb_pos : 0 < ‖b - w‖ := lt_of_lt_of_le (by positivity) hb_ge
    have hlog_le : |kernelDiff a b w| ≤ 2 * h / ‖a - w‖ := by
      dsimp [kernelDiff]
      calc |Real.log (‖a - w‖ / ‖b - w‖)|
          ≤ |‖a - w‖ - ‖b - w‖| / min ‖a - w‖ ‖b - w‖ :=
            abs_log_div_le_of_pos ha_pos hb_pos
        _ ≤ h / (‖a - w‖ / 2) :=
            div_le_div₀ (norm_nonneg _) hdiff_norm (by positivity) (le_min (by linarith) hb_ge)
        _ = 2 * h / ‖a - w‖ := by ring
    have hG_eq : G_shift w = (2 * h / ‖a - w‖) ^ 3 := by
      dsimp [G_shift, G]
      rw [norm_sub_rev, if_pos hw]
    rw [Real.norm_eq_abs, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hG_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) hlog_le 3
  have hfar_int : IntegrableOn (fun w : ℂ => ‖kernelDiff a b w‖ ^ (3 : ℝ))
      (ball a (2 * h))ᶜ volume := by
    refine hGshift_int.integrableOn.mono' hcube_meas_kd.restrict ?_
    filter_upwards [hfar_ae] with w hw
    rw [Real.norm_of_nonneg (by positivity)]
    exact hw
  have hfar_le : ∫ w in (ball a (2 * h))ᶜ, ‖kernelDiff a b w‖ ^ (3 : ℝ) ≤ 8 * Real.pi * h ^ 2 := by
    calc ∫ w in (ball a (2 * h))ᶜ, ‖kernelDiff a b w‖ ^ (3 : ℝ)
        ≤ ∫ w in (ball a (2 * h))ᶜ, G_shift w :=
          integral_mono_ae hfar_int hGshift_int.integrableOn hfar_ae
      _ ≤ ∫ w, G_shift w :=
          setIntegral_le_integral hGshift_int (Eventually.of_forall fun w => by
            dsimp [G_shift, G]; split_ifs <;> positivity)
      _ = 8 * Real.pi * h ^ 2 := hGshift_val
  have hfull_int : Integrable (fun w : ℂ => ‖kernelDiff a b w‖ ^ (3 : ℝ)) volume := by
    rw [← integrableOn_univ, ← union_compl_self (ball a (2 * h))]
    exact hnear_int.union hfar_int
  have hfull_le : ∫ w : ℂ, ‖kernelDiff a b w‖ ^ (3 : ℝ) ≤ cTermA * h ^ 2 := by
    rw [← integral_add_compl measurableSet_ball hfull_int]
    unfold cTermA
    linarith
  have hmem : MemLp (kernelDiff a b) (ENNReal.ofReal 3) volume := by
    rw [← integrable_norm_rpow_iff hmeas (by simp) (by simp)]
    simpa using hfull_int
  exact ⟨hmem, hfull_le⟩

private noncomputable def cConjSingle : ℝ :=
  max (volume.real unitDisk * (Real.log 2) ^ 3)
    (4 * (volume.real unitDisk * (Real.log 2) ^ 3 + 6 * Real.pi * cLog3))

private lemma cConjSingle_nonneg : 0 ≤ cConjSingle := by
  unfold cConjSingle
  exact le_trans (by positivity) (le_max_left _ _)

private lemma memLp_three_of_integrableOn_cube {μ : Measure ℂ} {f : ℂ → ℝ}
    (hmeas : AEStronglyMeasurable f μ) (hint : Integrable (fun w => |f w| ^ 3) μ) :
    MemLp f (ENNReal.ofReal 3) μ := by
  rw [← integrable_norm_rpow_iff hmeas (by simp) (by simp)]
  simpa [Real.norm_eq_abs, show ENNReal.toReal (ENNReal.ofReal 3) = (3 : ℕ) by norm_num,
    Real.rpow_natCast] using hint

private lemma conj_single_memLp_and_bound {z : ℂ} (hz : z ∈ unitDisk) :
    MemLp (fun w : ℂ => Real.log ‖1 - z * star w‖) (ENNReal.ofReal 3) (volume.restrict unitDisk) ∧
      ∫ w in unitDisk, |Real.log ‖1 - z * star w‖| ^ 3 ≤ cConjSingle := by
  have : IsFiniteMeasure (volume.restrict unitDisk) :=
    ⟨by simp [unitDisk]⟩
  have hz_lt : ‖z‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hz
  have hmeas : AEStronglyMeasurable (fun w : ℂ => Real.log ‖1 - z * star w‖)
      (volume.restrict unitDisk) := by
    refine Measurable.aestronglyMeasurable ?_
    exact (Real.measurable_log.comp (continuous_const.sub
      (continuous_const.mul continuous_star)).norm.measurable)
  by_cases hz_half : ‖z‖ ≤ 1 / 2
  · have hbound : ∀ w ∈ unitDisk, |Real.log ‖1 - z * star w‖| ≤ Real.log 2 := by
      intro w hw
      have hw_lt : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
      have hzw : ‖z * star w‖ ≤ 1 / 2 := by
        rw [norm_mul, norm_star]
        nlinarith [norm_nonneg z, norm_nonneg w]
      have hlo : 1 / 2 ≤ ‖1 - z * star w‖ := by
        have := norm_sub_norm_le (1 : ℂ) (z * star w)
        simp only [norm_one] at this
        linarith
      have hhi : ‖1 - z * star w‖ ≤ 2 := by
        calc ‖1 - z * star w‖ ≤ ‖(1 : ℂ)‖ + ‖z * star w‖ := norm_sub_le _ _
          _ ≤ 1 + 1 / 2 := by rw [norm_one]; linarith [hzw]
          _ ≤ 2 := by norm_num
      rw [abs_le]
      constructor
      · have := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hlo
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at this
        linarith
      · exact Real.log_le_log (by linarith) hhi
    have hint_dom : Integrable (fun _ : ℂ => (Real.log 2) ^ 3) (volume.restrict unitDisk) :=
      integrable_const _
    have hcube_meas : AEStronglyMeasurable (fun w : ℂ => |Real.log ‖1 - z * star w‖| ^ 3)
        (volume.restrict unitDisk) :=
      ((Real.measurable_log.comp (continuous_const.sub
        (continuous_const.mul continuous_star)).norm.measurable).abs.pow_const 3).aestronglyMeasurable
    have hint : Integrable (fun w : ℂ => |Real.log ‖1 - z * star w‖| ^ 3)
        (volume.restrict unitDisk) := by
      refine hint_dom.mono' hcube_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound w hw) 3
    have hle : ∫ w in unitDisk, |Real.log ‖1 - z * star w‖| ^ 3 ≤ cConjSingle := by
      calc ∫ w in unitDisk, |Real.log ‖1 - z * star w‖| ^ 3
          ≤ ∫ _ in unitDisk, (Real.log 2) ^ 3 := by
            refine integral_mono_ae hint hint_dom ?_
            filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
            exact pow_le_pow_left₀ (abs_nonneg _) (hbound w hw) 3
        _ = volume.real unitDisk * (Real.log 2) ^ 3 := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ cConjSingle := le_max_left _ _
    exact ⟨memLp_three_of_integrableOn_cube hmeas hint, hle⟩
  · push Not at hz_half
    have hz_pos : 0 < ‖z‖ := by linarith
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
    set a : ℂ := (star z)⁻¹
    have ha_norm : ‖a‖ = ‖z‖⁻¹ := by simp [a]
    have hsub_a : unitDisk ⊆ ball a 3 := by
      intro w hw
      have hw_lt : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
      rw [mem_ball, dist_eq_norm]
      calc ‖w - a‖ ≤ ‖w‖ + ‖a‖ := norm_sub_le _ _
        _ < 1 + ‖z‖⁻¹ := by rw [ha_norm]; linarith
        _ < 1 + 2 := by
            have : ‖z‖⁻¹ < 2 := by
              rw [inv_lt_comm₀ hz_pos (by norm_num : (0 : ℝ) < 2)]
              linarith
            linarith
        _ = 3 := by norm_num
    have hnear_full := integrableOn_ball_scaled_log a (by norm_num : (3 : ℝ) ≤ 3) zero_lt_one
    have hnear_disk : IntegrableOn (fun w : ℂ => |Real.log ‖a - w‖| ^ 3) unitDisk volume ∧
        ∫ w in unitDisk, |Real.log ‖a - w‖| ^ 3 ≤ 6 * Real.pi * cLog3 := by
      have h1 : (fun w : ℂ => |Real.log (‖a - w‖ / 1)| ^ 3) =
          (fun w : ℂ => |Real.log ‖a - w‖| ^ 3) := by
        ext w; simp
      have hb : ball a (3 * 1) = ball a 3 := by simp
      rw [h1, hb] at hnear_full
      refine ⟨hnear_full.1.mono_set hsub_a, le_trans ?_ (by simpa using hnear_full.2)⟩
      exact setIntegral_mono_set hnear_full.1 (Eventually.of_forall fun _ => by positivity)
        (LE.le.eventuallyLE hsub_a)
    have hsplit : ∀ w ∈ unitDisk, Real.log ‖1 - z * star w‖ =
        Real.log ‖z‖ + Real.log ‖a - w‖ := by
      intro w hw
      have hw_lt : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
      have hfac : 1 - z * star w = (-z) * star (w - a) := by
        have hsz : starRingEnd ℂ z ≠ 0 := star_ne_zero.mpr hz_ne
        have hss : starRingEnd ℂ (starRingEnd ℂ z) = z := by simp
        dsimp [a]
        rw [map_sub, map_inv₀, hss]
        field_simp [hsz]
        ring
      have hnorm_fac : ‖1 - z * star w‖ = ‖z‖ * ‖a - w‖ := by
        rw [hfac, norm_mul, norm_neg, norm_star, norm_sub_rev]
      have ha_gt1 : 1 < ‖a‖ := by
        rw [ha_norm]
        exact (one_lt_inv₀ hz_pos).mpr hz_lt
      have haw_pos : 0 < ‖a - w‖ := by
        have := norm_sub_norm_le a w
        linarith [le_abs_self (‖a‖ - ‖w‖)]
      rw [hnorm_fac]
      exact Real.log_mul hz_pos.ne' haw_pos.ne'
    have hlogz : |Real.log ‖z‖| ≤ Real.log 2 := by
      rw [abs_le]
      constructor
      · have := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hz_half.le
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at this
        linarith
      · exact le_trans (Real.log_le_log hz_pos hz_lt.le) (by simp [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
    have hdom_int : Integrable (fun w : ℂ => 4 * ((Real.log 2) ^ 3 + |Real.log ‖a - w‖| ^ 3))
        (volume.restrict unitDisk) :=
      ((integrable_const _).add hnear_disk.1).const_mul 4
    have hcube_meas : AEStronglyMeasurable (fun w : ℂ => |Real.log ‖1 - z * star w‖| ^ 3)
        (volume.restrict unitDisk) :=
      ((Real.measurable_log.comp (continuous_const.sub
        (continuous_const.mul continuous_star)).norm.measurable).abs.pow_const 3).aestronglyMeasurable
    have hint : Integrable (fun w : ℂ => |Real.log ‖1 - z * star w‖| ^ 3)
        (volume.restrict unitDisk) := by
      refine hdom_int.mono' hcube_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
      rw [Real.norm_of_nonneg (by positivity), hsplit w hw]
      calc |Real.log ‖z‖ + Real.log ‖a - w‖| ^ 3
          ≤ (|Real.log ‖z‖| + |Real.log ‖a - w‖|) ^ 3 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 3
        _ ≤ 4 * (|Real.log ‖z‖| ^ 3 + |Real.log ‖a - w‖| ^ 3) :=
            add_cube_le (abs_nonneg _) (abs_nonneg _)
        _ ≤ 4 * ((Real.log 2) ^ 3 + |Real.log ‖a - w‖| ^ 3) := by
            gcongr
    have hle : ∫ w in unitDisk, |Real.log ‖1 - z * star w‖| ^ 3 ≤ cConjSingle := by
      calc ∫ w in unitDisk, |Real.log ‖1 - z * star w‖| ^ 3
          ≤ ∫ w in unitDisk, 4 * ((Real.log 2) ^ 3 + |Real.log ‖a - w‖| ^ 3) := by
            refine integral_mono_ae hint hdom_int ?_
            filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
            rw [hsplit w hw]
            calc |Real.log ‖z‖ + Real.log ‖a - w‖| ^ 3
                ≤ (|Real.log ‖z‖| + |Real.log ‖a - w‖|) ^ 3 :=
                  pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 3
              _ ≤ 4 * (|Real.log ‖z‖| ^ 3 + |Real.log ‖a - w‖| ^ 3) :=
                  add_cube_le (abs_nonneg _) (abs_nonneg _)
              _ ≤ 4 * ((Real.log 2) ^ 3 + |Real.log ‖a - w‖| ^ 3) := by
                  gcongr
        _ = 4 * (volume.real unitDisk * (Real.log 2) ^ 3 +
              ∫ w in unitDisk, |Real.log ‖a - w‖| ^ 3) := by
            rw [integral_const_mul, integral_add (integrable_const _) hnear_disk.1,
              setIntegral_const, smul_eq_mul]
        _ ≤ 4 * (volume.real unitDisk * (Real.log 2) ^ 3 + 6 * Real.pi * cLog3) := by
            gcongr
            exact hnear_disk.2
        _ ≤ cConjSingle := le_max_right _ _
    exact ⟨memLp_three_of_integrableOn_cube hmeas hint, hle⟩

private noncomputable def cTermB : ℝ :=
  max (128 * cConjSingle) (max (16 * volume.real unitDisk)
    (4 * (volume.real unitDisk * 128 + 256 * cTermA)))

private lemma cTermB_pos : 0 < cTermB := by
  unfold cTermB
  have := cTermA_pos
  have : 0 < 256 * cTermA := by positivity
  have : 0 < 4 * (volume.real unitDisk * 128 + 256 * cTermA) := by positivity
  exact lt_of_lt_of_le this (le_trans (le_max_right _ _) (le_max_right _ _))

private noncomputable def conjKernelDiff (z₁ z₂ w : ℂ) : ℝ :=
  Real.log (‖1 - z₁ * star w‖ / ‖1 - z₂ * star w‖)

private lemma conjKernelDiff_memLp_and_bound {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ unitDisk) (hz₂ : z₂ ∈ unitDisk) :
    MemLp (conjKernelDiff z₁ z₂) (ENNReal.ofReal 3) (volume.restrict unitDisk) ∧
      ∫ w in unitDisk, ‖conjKernelDiff z₁ z₂ w‖ ^ (3 : ℝ) ≤ cTermB * ‖z₁ - z₂‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict unitDisk) :=
    ⟨by simp [unitDisk]⟩
  have hmeas : AEStronglyMeasurable (conjKernelDiff z₁ z₂) (volume.restrict unitDisk) := by
    refine Measurable.aestronglyMeasurable ?_
    exact Real.measurable_log.comp
      ((continuous_const.sub (continuous_const.mul continuous_star)).norm.measurable.div
        (continuous_const.sub (continuous_const.mul continuous_star)).norm.measurable)
  have hz1_lt : ‖z₁‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hz₁
  have hz2_lt : ‖z₂‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hz₂
  have hsplit_eq : ∀ w ∈ unitDisk, conjKernelDiff z₁ z₂ w =
      Real.log ‖1 - z₁ * star w‖ - Real.log ‖1 - z₂ * star w‖ := by
    intro w hw
    have hw_lt : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
    have h1_pos : 0 < ‖1 - z₁ * star w‖ := by
      have := norm_sub_norm_le (1 : ℂ) (z₁ * star w)
      simp only [norm_one, norm_mul, norm_star] at this
      have : ‖z₁‖ * ‖w‖ < 1 := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hz1_lt hw_lt.le
      linarith
    have h2_pos : 0 < ‖1 - z₂ * star w‖ := by
      have := norm_sub_norm_le (1 : ℂ) (z₂ * star w)
      simp only [norm_one, norm_mul, norm_star] at this
      have : ‖z₂‖ * ‖w‖ < 1 := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hz2_lt hw_lt.le
      linarith
    dsimp [conjKernelDiff]
    exact Real.log_div h1_pos.ne' h2_pos.ne'
  have hs1 := conj_single_memLp_and_bound hz₁
  have hs2 := conj_single_memLp_and_bound hz₂
  have hmem : MemLp (conjKernelDiff z₁ z₂) (ENNReal.ofReal 3) (volume.restrict unitDisk) := by
    refine MemLp.ae_eq ?_ (hs1.1.sub hs2.1)
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    exact (hsplit_eq w hw).symm
  have hint_cube : Integrable (fun w : ℂ => ‖conjKernelDiff z₁ z₂ w‖ ^ (3 : ℝ))
      (volume.restrict unitDisk) := by
    simpa using (integrable_norm_rpow_iff hmeas (by simp) (by simp)).mpr hmem
  refine ⟨hmem, ?_⟩
  set h := ‖z₁ - z₂‖
  have hrpow3 : ∀ x : ℝ, ‖x‖ ^ (3 : ℝ) = |x| ^ 3 := fun x => by
    rw [Real.norm_eq_abs, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp_rw [hrpow3]
  by_cases h_ge : 1 / 4 ≤ h
  · have hint1 : Integrable (fun w : ℂ => |Real.log ‖1 - z₁ * star w‖| ^ 3)
        (volume.restrict unitDisk) := by
      simpa [hrpow3] using (integrable_norm_rpow_iff hs1.1.aestronglyMeasurable (by simp) (by simp)).mpr hs1.1
    have hint2 : Integrable (fun w : ℂ => |Real.log ‖1 - z₂ * star w‖| ^ 3)
        (volume.restrict unitDisk) := by
      simpa [hrpow3] using (integrable_norm_rpow_iff hs2.1.aestronglyMeasurable (by simp) (by simp)).mpr hs2.1
    have hdom_int := (hint1.add hint2).const_mul 4
    have hdom_ae : ∀ᵐ w ∂(volume.restrict unitDisk), |conjKernelDiff z₁ z₂ w| ^ 3 ≤
        4 * (|Real.log ‖1 - z₁ * star w‖| ^ 3 + |Real.log ‖1 - z₂ * star w‖| ^ 3) := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
      rw [hsplit_eq w hw]
      calc |Real.log ‖1 - z₁ * star w‖ - Real.log ‖1 - z₂ * star w‖| ^ 3
          ≤ (|Real.log ‖1 - z₁ * star w‖| + |Real.log ‖1 - z₂ * star w‖|) ^ 3 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) 3
        _ ≤ 4 * (|Real.log ‖1 - z₁ * star w‖| ^ 3 + |Real.log ‖1 - z₂ * star w‖| ^ 3) :=
            add_cube_le (abs_nonneg _) (abs_nonneg _)
    calc ∫ w in unitDisk, |conjKernelDiff z₁ z₂ w| ^ 3
        ≤ ∫ w in unitDisk, 4 * (|Real.log ‖1 - z₁ * star w‖| ^ 3 + |Real.log ‖1 - z₂ * star w‖| ^ 3) :=
          integral_mono_ae (by simpa [hrpow3] using hint_cube) hdom_int hdom_ae
      _ = 4 * ((∫ w in unitDisk, |Real.log ‖1 - z₁ * star w‖| ^ 3) +
            (∫ w in unitDisk, |Real.log ‖1 - z₂ * star w‖| ^ 3)) := by
          rw [integral_const_mul, integral_add hint1 hint2]
      _ ≤ 4 * (cConjSingle + cConjSingle) :=
          mul_le_mul_of_nonneg_left (add_le_add hs1.2 hs2.2) (by norm_num)
      _ = 8 * cConjSingle := by ring
      _ ≤ (128 * cConjSingle) * h ^ 2 := by
          have hh2 : (1 : ℝ) ≤ 16 * h ^ 2 := by nlinarith
          have hc0 := cConjSingle_nonneg
          calc 8 * cConjSingle = (8 * cConjSingle) * 1 := by ring
            _ ≤ (8 * cConjSingle) * (16 * h ^ 2) :=
                mul_le_mul_of_nonneg_left hh2 (by positivity)
            _ = (128 * cConjSingle) * h ^ 2 := by ring
      _ ≤ cTermB * h ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg h)
          unfold cTermB
          exact le_max_left _ _
  · push Not at h_ge
    by_cases h_small : ‖z₁‖ ≤ 1 / 2 ∧ ‖z₂‖ ≤ 1 / 2
    · have hpt : ∀ w ∈ unitDisk, |conjKernelDiff z₁ z₂ w| ^ 3 ≤ (2 * h) ^ 3 := by
        intro w hw
        have hw_lt : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
        have hlo1 : 1 / 2 ≤ ‖1 - z₁ * star w‖ := by
          have := norm_sub_norm_le (1 : ℂ) (z₁ * star w)
          simp only [norm_one, norm_mul, norm_star] at this
          have : ‖z₁‖ * ‖w‖ ≤ 1 / 2 := by nlinarith [h_small.1, norm_nonneg w]
          linarith
        have hlo2 : 1 / 2 ≤ ‖1 - z₂ * star w‖ := by
          have := norm_sub_norm_le (1 : ℂ) (z₂ * star w)
          simp only [norm_one, norm_mul, norm_star] at this
          have : ‖z₂‖ * ‖w‖ ≤ 1 / 2 := by nlinarith [h_small.2, norm_nonneg w]
          linarith
        have hdiff : |‖1 - z₁ * star w‖ - ‖1 - z₂ * star w‖| ≤ h := by
          calc |‖1 - z₁ * star w‖ - ‖1 - z₂ * star w‖|
              ≤ ‖(1 - z₁ * star w) - (1 - z₂ * star w)‖ := abs_norm_sub_norm_le _ _
            _ = ‖(z₂ - z₁) * star w‖ := by ring_nf
            _ = h * ‖w‖ := by rw [norm_mul, norm_sub_rev, norm_star]
            _ ≤ h * 1 := mul_le_mul_of_nonneg_left hw_lt.le (norm_nonneg _)
            _ = h := mul_one _
        have hlog_le : |conjKernelDiff z₁ z₂ w| ≤ 2 * h := by
          dsimp [conjKernelDiff]
          calc |Real.log (‖1 - z₁ * star w‖ / ‖1 - z₂ * star w‖)|
              ≤ |‖1 - z₁ * star w‖ - ‖1 - z₂ * star w‖| /
                  min ‖1 - z₁ * star w‖ ‖1 - z₂ * star w‖ :=
                abs_log_div_le_of_pos (by linarith) (by linarith)
            _ ≤ h / (1 / 2) :=
                div_le_div₀ (norm_nonneg _) hdiff (by norm_num) (le_min hlo1 hlo2)
            _ = 2 * h := by ring
        exact pow_le_pow_left₀ (abs_nonneg _) hlog_le 3
      calc ∫ w in unitDisk, |conjKernelDiff z₁ z₂ w| ^ 3
          ≤ ∫ _ in unitDisk, (2 * h) ^ 3 := by
            refine integral_mono_ae (by simpa [hrpow3] using hint_cube) (integrable_const _) ?_
            filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
            exact hpt w hw
        _ = volume.real unitDisk * (8 * h * h ^ 2) := by
            rw [setIntegral_const, smul_eq_mul]; ring
        _ ≤ volume.real unitDisk * (2 * h ^ 2) := by
            have hh_le : 8 * h * h ^ 2 ≤ 2 * h ^ 2 := by nlinarith [sq_nonneg h]
            exact mul_le_mul_of_nonneg_left hh_le measureReal_nonneg
        _ = (2 * volume.real unitDisk) * h ^ 2 := by ring
        _ ≤ (16 * volume.real unitDisk) * h ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg h)
            linarith [measureReal_nonneg (μ := volume) (s := unitDisk)]
        _ ≤ cTermB * h ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg h)
            unfold cTermB
            exact le_trans (le_max_left _ _) (le_max_right _ _)
    · have hz_big : 1 / 4 < ‖z₁‖ ∧ 1 / 4 < ‖z₂‖ := by
        have hsub1 : |‖z₁‖ - ‖z₂‖| ≤ h := abs_norm_sub_norm_le _ _
        by_cases h1 : 1 / 2 < ‖z₁‖
        · constructor
          · linarith
          · have := (abs_le.mp hsub1).2; linarith
        · push Not at h1
          have h2 : 1 / 2 < ‖z₂‖ := by
            by_contra h2le; push Not at h2le; exact h_small ⟨h1, h2le⟩
          constructor
          · have := (abs_le.mp hsub1).1; linarith
          · linarith
      have hz1_pos : 0 < ‖z₁‖ := by linarith [hz_big.1]
      have hz2_pos : 0 < ‖z₂‖ := by linarith [hz_big.2]
      have hz1_ne : z₁ ≠ 0 := norm_pos_iff.mp hz1_pos
      have hz2_ne : z₂ ≠ 0 := norm_pos_iff.mp hz2_pos
      set a : ℂ := (star z₁)⁻¹
      set b : ℂ := (star z₂)⁻¹
      have hfac_eq : ∀ w ∈ unitDisk, conjKernelDiff z₁ z₂ w =
          Real.log (‖z₁‖ / ‖z₂‖) + kernelDiff a b w := by
        intro w hw
        have hw_lt : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
        have hfac1 : 1 - z₁ * star w = (-z₁) * star (w - a) := by
          have hs : starRingEnd ℂ z₁ ≠ 0 := star_ne_zero.mpr hz1_ne
          have hss : starRingEnd ℂ (starRingEnd ℂ z₁) = z₁ := by simp
          dsimp [a]
          rw [map_sub, map_inv₀, hss]
          field_simp [hs]
          ring
        have hfac2 : 1 - z₂ * star w = (-z₂) * star (w - b) := by
          have hs : starRingEnd ℂ z₂ ≠ 0 := star_ne_zero.mpr hz2_ne
          have hss : starRingEnd ℂ (starRingEnd ℂ z₂) = z₂ := by simp
          dsimp [b]
          rw [map_sub, map_inv₀, hss]
          field_simp [hs]
          ring
        have hn1 : ‖1 - z₁ * star w‖ = ‖z₁‖ * ‖a - w‖ := by
          rw [hfac1, norm_mul, norm_neg, norm_star, norm_sub_rev]
        have hn2 : ‖1 - z₂ * star w‖ = ‖z₂‖ * ‖b - w‖ := by
          rw [hfac2, norm_mul, norm_neg, norm_star, norm_sub_rev]
        have ha_gt1 : 1 < ‖a‖ := by
          rw [show ‖a‖ = ‖z₁‖⁻¹ by simp [a]]
          exact (one_lt_inv₀ hz1_pos).mpr hz1_lt
        have hb_gt1 : 1 < ‖b‖ := by
          rw [show ‖b‖ = ‖z₂‖⁻¹ by simp [b]]
          exact (one_lt_inv₀ hz2_pos).mpr hz2_lt
        have haw_pos : 0 < ‖a - w‖ := by
          have := norm_sub_norm_le a w
          linarith [le_abs_self (‖a‖ - ‖w‖)]
        have hbw_pos : 0 < ‖b - w‖ := by
          have := norm_sub_norm_le b w
          linarith [le_abs_self (‖b‖ - ‖w‖)]
        dsimp [conjKernelDiff, kernelDiff]
        change Real.log (‖1 - z₁ * star w‖ / ‖1 - z₂ * star w‖) = _
        rw [hn1, hn2, mul_div_mul_comm]
        exact Real.log_mul (div_pos hz1_pos hz2_pos).ne' (div_pos haw_pos hbw_pos).ne'
      have hratio_le : |Real.log (‖z₁‖ / ‖z₂‖)| ≤ 4 * h := by
        have hdiff : |‖z₁‖ - ‖z₂‖| ≤ h := abs_norm_sub_norm_le _ _
        calc |Real.log (‖z₁‖ / ‖z₂‖)|
            ≤ |‖z₁‖ - ‖z₂‖| / min ‖z₁‖ ‖z₂‖ := abs_log_div_le_of_pos hz1_pos hz2_pos
          _ ≤ h / (1 / 4) :=
              div_le_div₀ (norm_nonneg _) hdiff (by norm_num) (le_min hz_big.1.le hz_big.2.le)
          _ = 4 * h := by ring
      have hab_norm : ‖a - b‖ ≤ 16 * h := by
        have hab_eq : a - b = (star z₂ - star z₁) / (star z₁ * star z₂) := by
          dsimp [a, b]
          have hs1 : starRingEnd ℂ z₁ ≠ 0 := star_ne_zero.mpr hz1_ne
          have hs2 : starRingEnd ℂ z₂ ≠ 0 := star_ne_zero.mpr hz2_ne
          rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hs1 hs2]
          ring
        have heq_sub : star z₂ - star z₁ = star (z₂ - z₁) := (star_sub z₂ z₁).symm
        rw [hab_eq, norm_div, norm_mul, heq_sub, norm_star, norm_star, norm_star, norm_sub_rev]
        have hprod : (1 / 16 : ℝ) ≤ ‖z₁‖ * ‖z₂‖ := by nlinarith [hz_big.1, hz_big.2]
        calc h / (‖z₁‖ * ‖z₂‖) ≤ h / (1 / 16) :=
              div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hprod
          _ = 16 * h := by ring
      have hkA := kernelDiff_memLp_and_bound a b
      have hfull_int : Integrable (fun w : ℂ => |kernelDiff a b w| ^ 3) volume := by
        have hfull := (integrable_norm_rpow_iff hkA.1.aestronglyMeasurable (by simp) (by simp)).mpr hkA.1
        simpa [hrpow3] using hfull
      have hkA_int_disk : Integrable (fun w : ℂ => |kernelDiff a b w| ^ 3)
          (volume.restrict unitDisk) := hfull_int.integrableOn
      have hkA_val_disk : ∫ w in unitDisk, |kernelDiff a b w| ^ 3 ≤ cTermA * (16 * h) ^ 2 := by
        calc ∫ w in unitDisk, |kernelDiff a b w| ^ 3
            ≤ ∫ w : ℂ, |kernelDiff a b w| ^ 3 :=
              setIntegral_le_integral hfull_int (Eventually.of_forall fun _ => by positivity)
          _ ≤ cTermA * ‖a - b‖ ^ 2 := by simpa [hrpow3] using hkA.2
          _ ≤ cTermA * (16 * h) ^ 2 := by
              gcongr
              exact cTermA_pos.le
      have hdom_int := ((integrable_const ((4 * h) ^ 3)).add hkA_int_disk).const_mul 4
      calc ∫ w in unitDisk, |conjKernelDiff z₁ z₂ w| ^ 3
          ≤ ∫ w in unitDisk, 4 * ((4 * h) ^ 3 + |kernelDiff a b w| ^ 3) := by
            refine integral_mono_ae (by simpa [hrpow3] using hint_cube) hdom_int ?_
            filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
            rw [hfac_eq w hw]
            calc |Real.log (‖z₁‖ / ‖z₂‖) + kernelDiff a b w| ^ 3
                ≤ (|Real.log (‖z₁‖ / ‖z₂‖)| + |kernelDiff a b w|) ^ 3 :=
                  pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 3
              _ ≤ 4 * (|Real.log (‖z₁‖ / ‖z₂‖)| ^ 3 + |kernelDiff a b w| ^ 3) :=
                  add_cube_le (abs_nonneg _) (abs_nonneg _)
              _ ≤ 4 * ((4 * h) ^ 3 + |kernelDiff a b w| ^ 3) := by
                  gcongr
        _ = 4 * (volume.real unitDisk * (64 * h * h ^ 2) +
              ∫ w in unitDisk, |kernelDiff a b w| ^ 3) := by
            rw [integral_const_mul, integral_add (integrable_const _) hkA_int_disk,
              setIntegral_const, smul_eq_mul]
            ring
        _ ≤ 4 * (volume.real unitDisk * (128 * h ^ 2) + cTermA * (16 * h) ^ 2) := by
            have h64 : 64 * h * h ^ 2 ≤ 128 * h ^ 2 := by nlinarith [sq_nonneg h]
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ hkA_val_disk) (by norm_num)
            exact mul_le_mul_of_nonneg_left h64 measureReal_nonneg
        _ = (4 * (volume.real unitDisk * 128 + 256 * cTermA)) * h ^ 2 := by ring
        _ ≤ cTermB * h ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg h)
            unfold cTermB
            exact le_trans (le_max_right _ _) (le_max_right _ _)

end KernelBounds

section MainProof

private noncomputable def greenKernel (z w : ℂ) : ℝ :=
  Real.log (‖z - w‖ / ‖1 - z * star w‖)

private lemma greenKernel_memLp {z : ℂ} (hz : z ∈ unitDisk) :
    MemLp (greenKernel z) (ENNReal.ofReal 3) (volume.restrict unitDisk) := by
  have hz_lt : ‖z‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hz
  have h1 : MemLp (fun w : ℂ => Real.log ‖z - w‖) (ENNReal.ofReal 3) (volume.restrict unitDisk) := by
    have hmeas : AEStronglyMeasurable (fun w : ℂ => Real.log ‖z - w‖)
        (volume.restrict unitDisk) :=
      (Real.measurable_log.comp (continuous_const.sub continuous_id).norm.measurable).aestronglyMeasurable
    have hsub : unitDisk ⊆ ball z 2 := by
      intro w hw
      have hw_lt : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
      rw [mem_ball, dist_eq_norm]
      calc ‖w - z‖ ≤ ‖w‖ + ‖z‖ := norm_sub_le _ _
        _ < 1 + 1 := add_lt_add hw_lt hz_lt
        _ = 2 := by norm_num
    have hb := integrableOn_ball_scaled_log z (by norm_num : (2 : ℝ) ≤ 3) zero_lt_one
    have hb2 : IntegrableOn (fun w : ℂ => |Real.log ‖z - w‖| ^ 3) unitDisk volume := by
      have heq : (fun w : ℂ => |Real.log ‖z - w‖| ^ 3) =
          (fun w : ℂ => |Real.log (‖z - w‖ / 1)| ^ 3) := by ext w; simp
      rw [heq]
      exact hb.1.mono_set (le_trans hsub (by simp))
    refine memLp_three_of_integrableOn_cube hmeas hb2
  have h2 := (conj_single_memLp_and_bound hz).1
  refine MemLp.ae_eq ?_ (h1.sub h2)
  have hne : ∀ᵐ w : ℂ ∂volume, w ≠ z := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_ball] with w hwz hw
  have hw_lt : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
  have hnum : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz.symm)
  have hden : 0 < ‖1 - z * star w‖ := by
    have := norm_sub_norm_le (1 : ℂ) (z * star w)
    simp only [norm_one, norm_mul, norm_star] at this
    have : ‖z‖ * ‖w‖ < 1 := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hz_lt hw_lt.le
    linarith
  dsimp [greenKernel]
  exact (Real.log_div hnum.ne' hden.ne').symm

theorem main_proof :
    ∀ (g : ℂ → ℝ),
      MemLp g ((3 : ℝ≥0∞) / 2) (volume.restrict unitDisk) →
        ∃ C : ℝ≥0, HolderOnWith C ((2 : ℝ≥0) / 3) (greenPotential g) unitDisk := by
  intro g hg
  have h32_eq : ((3 : ℝ≥0∞) / 2) = ENNReal.ofReal (3 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have h3_eq : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
  have : ENNReal.HolderTriple (3 : ℝ≥0∞) ((3 : ℝ≥0∞) / 2) 1 := by
    refine ⟨?_⟩
    rw [inv_one, ENNReal.inv_div (by norm_num) (by norm_num), ← one_div,
      ← ENNReal.add_div, show (1 : ℝ≥0∞) + 2 = 3 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  have hpq : (3 : ℝ).HolderConjugate (3 / 2 : ℝ) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hg_real : MemLp g (ENNReal.ofReal (3 / 2 : ℝ)) (volume.restrict unitDisk) := by
    rw [← h32_eq]; exact hg
  have h32_ne_zero : (3 : ℝ≥0∞) / 2 ≠ 0 := by rw [h32_eq]; simp
  have h32_ne_top : (3 : ℝ≥0∞) / 2 ≠ ⊤ := by rw [h32_eq]; exact ENNReal.ofReal_ne_top
  have hg_pow_int : Integrable (fun w : ℂ => ‖g w‖ ^ (3 / 2 : ℝ)) (volume.restrict unitDisk) := by
    have := (integrable_norm_rpow_iff hg.aestronglyMeasurable h32_ne_zero h32_ne_top).mpr hg
    rwa [h32_eq, ENNReal.toReal_ofReal (by norm_num)] at this
  set Gnorm : ℝ := (∫ w in unitDisk, ‖g w‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
  have hGnorm_nn : 0 ≤ Gnorm := Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  set Ctot : ℝ := Real.pi⁻¹ * (cTermA ^ (1 / 3 : ℝ) + cTermB ^ (1 / 3 : ℝ)) * Gnorm
  have hCtot_nn : 0 ≤ Ctot := by
    have := cTermA_pos
    have := cTermB_pos
    have := Real.pi_pos
    positivity
  let C_nn : ℝ≥0 := ⟨Ctot, hCtot_nn⟩
  refine ⟨C_nn, ?_⟩
  intro z₁ hz₁ z₂ hz₂
  have hk1 : MemLp (greenKernel z₁) (3 : ℝ≥0∞) (volume.restrict unitDisk) := by
    rw [h3_eq]; exact greenKernel_memLp hz₁
  have hk2 : MemLp (greenKernel z₂) (3 : ℝ≥0∞) (volume.restrict unitDisk) := by
    rw [h3_eq]; exact greenKernel_memLp hz₂
  have hint1 : Integrable (fun w => greenKernel z₁ w * g w) (volume.restrict unitDisk) :=
    hk1.integrable_mul hg
  have hint2 : Integrable (fun w => greenKernel z₂ w * g w) (volume.restrict unitDisk) :=
    hk2.integrable_mul hg
  have hdiff_eq : greenPotential g z₁ - greenPotential g z₂ =
      Real.pi⁻¹ * ∫ w in unitDisk, (greenKernel z₁ w - greenKernel z₂ w) * g w := by
    change Real.pi⁻¹ * (∫ w in unitDisk, greenKernel z₁ w * g w) -
        Real.pi⁻¹ * (∫ w in unitDisk, greenKernel z₂ w * g w) = _
    rw [← mul_sub, ← integral_sub hint1 hint2]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun w => by ring)
  have hdist_le : dist (greenPotential g z₁) (greenPotential g z₂) ≤
      Ctot * (dist z₁ z₂) ^ (2 / 3 : ℝ) := by
    rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
    have hkA := kernelDiff_memLp_and_bound z₁ z₂
    have hkB := conjKernelDiff_memLp_and_bound hz₁ hz₂
    have hkd_ae : ∀ᵐ w ∂(volume.restrict unitDisk),
        greenKernel z₁ w - greenKernel z₂ w = kernelDiff z₁ z₂ w - conjKernelDiff z₁ z₂ w := by
      have hne1 : ∀ᵐ w : ℂ ∂volume, w ≠ z₁ := by rw [ae_iff]; simp
      have hne2 : ∀ᵐ w : ℂ ∂volume, w ≠ z₂ := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_of_ae hne1, ae_restrict_of_ae hne2,
        ae_restrict_mem measurableSet_ball] with w hw1 hw2 hw
      have hw_lt : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
      have hz1_lt : ‖z₁‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hz₁
      have hz2_lt : ‖z₂‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hz₂
      have hn1 : 0 < ‖z₁ - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw1.symm)
      have hn2 : 0 < ‖z₂ - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw2.symm)
      have hd1 : 0 < ‖1 - z₁ * star w‖ := by
        have := norm_sub_norm_le (1 : ℂ) (z₁ * star w)
        simp only [norm_one, norm_mul, norm_star] at this
        have : ‖z₁‖ * ‖w‖ < 1 := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hz1_lt hw_lt.le
        linarith
      have hd2 : 0 < ‖1 - z₂ * star w‖ := by
        have := norm_sub_norm_le (1 : ℂ) (z₂ * star w)
        simp only [norm_one, norm_mul, norm_star] at this
        have : ‖z₂‖ * ‖w‖ < 1 := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hz2_lt hw_lt.le
        linarith
      change Real.log (‖z₁ - w‖ / ‖1 - z₁ * star w‖) -
          Real.log (‖z₂ - w‖ / ‖1 - z₂ * star w‖) =
        Real.log (‖z₁ - w‖ / ‖z₂ - w‖) -
          Real.log (‖1 - z₁ * star w‖ / ‖1 - z₂ * star w‖)
      rw [Real.log_div hn1.ne' hd1.ne', Real.log_div hn2.ne' hd2.ne',
        Real.log_div hn1.ne' hn2.ne', Real.log_div hd1.ne' hd2.ne']
      ring
    have hkA_disk : MemLp (kernelDiff z₁ z₂) (ENNReal.ofReal 3) (volume.restrict unitDisk) :=
      hkA.1.mono_measure Measure.restrict_le_self
    have hkA_3 : MemLp (kernelDiff z₁ z₂) (3 : ℝ≥0∞) (volume.restrict unitDisk) := by
      rw [h3_eq]; exact hkA_disk
    have hkB_3 : MemLp (conjKernelDiff z₁ z₂) (3 : ℝ≥0∞) (volume.restrict unitDisk) := by
      rw [h3_eq]; exact hkB.1
    have hint_diff : Integrable (fun w => (kernelDiff z₁ z₂ w - conjKernelDiff z₁ z₂ w) * g w)
        (volume.restrict unitDisk) :=
      (hkA_3.sub hkB_3).integrable_mul hg
    have hint_A_g : Integrable (fun w => ‖kernelDiff z₁ z₂ w‖ * ‖g w‖)
        (volume.restrict unitDisk) := by
      have := hkA_3.integrable_mul hg
      exact this.norm.congr (Eventually.of_forall fun w => by simp [norm_mul])
    have hint_B_g : Integrable (fun w => ‖conjKernelDiff z₁ z₂ w‖ * ‖g w‖)
        (volume.restrict unitDisk) := by
      have := hkB_3.integrable_mul hg
      exact this.norm.congr (Eventually.of_forall fun w => by simp [norm_mul])
    have hsplit_int : |∫ w in unitDisk, (greenKernel z₁ w - greenKernel z₂ w) * g w| ≤
        (∫ w in unitDisk, ‖kernelDiff z₁ z₂ w‖ * ‖g w‖) +
          (∫ w in unitDisk, ‖conjKernelDiff z₁ z₂ w‖ * ‖g w‖) := by
      have heq_ae : ∫ w in unitDisk, (greenKernel z₁ w - greenKernel z₂ w) * g w =
          ∫ w in unitDisk, (kernelDiff z₁ z₂ w - conjKernelDiff z₁ z₂ w) * g w := by
        refine integral_congr_ae ?_
        filter_upwards [hkd_ae] with w hw
        rw [hw]
      rw [heq_ae]
      calc |∫ w in unitDisk, (kernelDiff z₁ z₂ w - conjKernelDiff z₁ z₂ w) * g w|
          ≤ ∫ w in unitDisk, ‖(kernelDiff z₁ z₂ w - conjKernelDiff z₁ z₂ w) * g w‖ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ w in unitDisk, (‖kernelDiff z₁ z₂ w‖ * ‖g w‖ + ‖conjKernelDiff z₁ z₂ w‖ * ‖g w‖) := by
            refine integral_mono hint_diff.norm (hint_A_g.add hint_B_g) fun w => ?_
            rw [norm_mul, ← add_mul]
            exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
        _ = (∫ w in unitDisk, ‖kernelDiff z₁ z₂ w‖ * ‖g w‖) +
              (∫ w in unitDisk, ‖conjKernelDiff z₁ z₂ w‖ * ‖g w‖) :=
            integral_add hint_A_g hint_B_g
    have hholderA : ∫ w in unitDisk, ‖kernelDiff z₁ z₂ w‖ * ‖g w‖ ≤
        (∫ w in unitDisk, ‖kernelDiff z₁ z₂ w‖ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) * Gnorm := by
      simpa [Gnorm, show (1 / (3 / 2 : ℝ) : ℝ) = 2 / 3 by norm_num] using
        integral_mul_norm_le_Lp_mul_Lq hpq hkA_disk hg_real
    have hholderB : ∫ w in unitDisk, ‖conjKernelDiff z₁ z₂ w‖ * ‖g w‖ ≤
        (∫ w in unitDisk, ‖conjKernelDiff z₁ z₂ w‖ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) * Gnorm := by
      simpa [Gnorm, show (1 / (3 / 2 : ℝ) : ℝ) = 2 / 3 by norm_num] using
        integral_mul_norm_le_Lp_mul_Lq hpq hkB.1 hg_real
    have hnormA : (∫ w in unitDisk, ‖kernelDiff z₁ z₂ w‖ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) ≤
        cTermA ^ (1 / 3 : ℝ) * (dist z₁ z₂) ^ (2 / 3 : ℝ) := by
      have hkA_disk_int : Integrable (fun w : ℂ => ‖kernelDiff z₁ z₂ w‖ ^ (3 : ℝ)) volume := by
        simpa using (integrable_norm_rpow_iff hkA.1.aestronglyMeasurable (by simp) (by simp)).mpr hkA.1
      have hle1 : ∫ w in unitDisk, ‖kernelDiff z₁ z₂ w‖ ^ (3 : ℝ) ≤ cTermA * (dist z₁ z₂) ^ 2 := by
        rw [dist_eq_norm]
        exact le_trans (setIntegral_le_integral hkA_disk_int (Eventually.of_forall fun _ => by positivity))
          hkA.2
      calc (∫ w in unitDisk, ‖kernelDiff z₁ z₂ w‖ ^ (3 : ℝ)) ^ (1 / 3 : ℝ)
          ≤ (cTermA * (dist z₁ z₂) ^ 2) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hle1 (by norm_num)
        _ = cTermA ^ (1 / 3 : ℝ) * ((dist z₁ z₂) ^ 2) ^ (1 / 3 : ℝ) :=
            Real.mul_rpow cTermA_pos.le (sq_nonneg _)
        _ = cTermA ^ (1 / 3 : ℝ) * (dist z₁ z₂) ^ (2 / 3 : ℝ) := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul dist_nonneg]
            norm_num
    have hnormB : (∫ w in unitDisk, ‖conjKernelDiff z₁ z₂ w‖ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) ≤
        cTermB ^ (1 / 3 : ℝ) * (dist z₁ z₂) ^ (2 / 3 : ℝ) := by
      have hle1 : ∫ w in unitDisk, ‖conjKernelDiff z₁ z₂ w‖ ^ (3 : ℝ) ≤ cTermB * (dist z₁ z₂) ^ 2 := by
        rw [dist_eq_norm]; exact hkB.2
      calc (∫ w in unitDisk, ‖conjKernelDiff z₁ z₂ w‖ ^ (3 : ℝ)) ^ (1 / 3 : ℝ)
          ≤ (cTermB * (dist z₁ z₂) ^ 2) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hle1 (by norm_num)
        _ = cTermB ^ (1 / 3 : ℝ) * ((dist z₁ z₂) ^ 2) ^ (1 / 3 : ℝ) :=
            Real.mul_rpow cTermB_pos.le (sq_nonneg _)
        _ = cTermB ^ (1 / 3 : ℝ) * (dist z₁ z₂) ^ (2 / 3 : ℝ) := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul dist_nonneg]
            norm_num
    calc Real.pi⁻¹ * |∫ w in unitDisk, (greenKernel z₁ w - greenKernel z₂ w) * g w|
        ≤ Real.pi⁻¹ * ((∫ w in unitDisk, ‖kernelDiff z₁ z₂ w‖ * ‖g w‖) +
            (∫ w in unitDisk, ‖conjKernelDiff z₁ z₂ w‖ * ‖g w‖)) := by
          gcongr
      _ ≤ Real.pi⁻¹ * ((cTermA ^ (1 / 3 : ℝ) * (dist z₁ z₂) ^ (2 / 3 : ℝ)) * Gnorm +
            (cTermB ^ (1 / 3 : ℝ) * (dist z₁ z₂) ^ (2 / 3 : ℝ)) * Gnorm) := by
          gcongr
          · exact hholderA.trans (mul_le_mul_of_nonneg_right hnormA hGnorm_nn)
          · exact hholderB.trans (mul_le_mul_of_nonneg_right hnormB hGnorm_nn)
      _ = Ctot * (dist z₁ z₂) ^ (2 / 3 : ℝ) := by
          dsimp [Ctot]
          ring
  rw [edist_dist, edist_dist]
  calc ENNReal.ofReal (dist (greenPotential g z₁) (greenPotential g z₂))
      ≤ ENNReal.ofReal (Ctot * (dist z₁ z₂) ^ (2 / 3 : ℝ)) :=
        ENNReal.ofReal_le_ofReal hdist_le
    _ = ENNReal.ofReal Ctot * ENNReal.ofReal ((dist z₁ z₂) ^ (2 / 3 : ℝ)) :=
        ENNReal.ofReal_mul hCtot_nn
    _ = (C_nn : ℝ≥0∞) *
          (ENNReal.ofReal (dist z₁ z₂)) ^ (((2 : ℝ≥0) / 3 : ℝ≥0) : ℝ) := by
        rw [ENNReal.ofReal_eq_coe_nnreal hCtot_nn,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num)]
        simp only [NNReal.coe_div, NNReal.coe_ofNat]
        rfl

end MainProof

end MO382918

theorem OMA.solution : type_of% @OMA.S_mo_382918.main :=
  MO382918.main_proof
