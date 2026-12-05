import OMAStatements.S_mo_376176

/-!
Proof of MathOverflow 376176 (Tauberian theorem converse / Wiener-Ikehara).

1. Every Stieltjes measure on `ℝ` is locally finite (`SigmaFinite`).
2. Fubini / integration by parts on `(1, ∞)`: for `1 < z.re` and `s` growing at
   most linearly on `[1, ∞)`, `v ↦ (v : ℂ) ^ (-z)` is `s.measure`-integrable on
   `Set.Ici 1` and
   `∫ v in Ici 1, v ^ (-z) ds(v) = s.measure {1} + z * ∫ t in Ioi 1, (s t - s 1) * t ^ (-z - 1) dt`.
3. Part 1: Korevaar's Tauberian converse in any Stolz sector
   `{z | 1 < z.re ∧ |arg (z - 1)| ≤ θ₀}` (`0 ≤ θ₀ < π / 2`).
4. Part 2: When `0 < c ≤ s v / v ≤ C` eventually, `(x - 1) ∫ v ^ (-x) ds(v)`
   eventually lies in `[c - ε, C + ε]` as `x → 1⁺`.
5. Part 3: Explicit smooth monotone counterexample
   `sFun t = max t 0 * (2 + 1/4 * sin (1/8 * log (log (max t 1 + exp 2))))`
   with `7/4 ≤ sFun v / v ≤ 9/4`, `liminf ≤ 7/4 < 9/4 ≤ limsup`, and no limit
   of `(x - 1) * ∫ v ^ (-x) ds(v)` as `x → 1⁺`.
-/

namespace OMA.P376176

open Filter MeasureTheory Topology

private lemma isLocallyFiniteMeasure_stieltjes (s : StieltjesFunction ℝ) :
    IsLocallyFiniteMeasure s.measure := by
  refine ⟨fun x => ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
  refine lt_of_le_of_lt (measure_mono Set.Ioo_subset_Ioc_self) ?_
  rw [s.measure_Ioc]
  exact ENNReal.ofReal_lt_top

private lemma integrableOn_Ici_one_iff_Ioi {E : Type*} [NormedAddCommGroup E]
    (s : StieltjesFunction ℝ) (f : ℝ → E) :
    IntegrableOn f (Set.Ici 1) s.measure ↔ IntegrableOn f (Set.Ioi 1) s.measure := by
  have hfin : s.measure {(1 : ℝ)} < ⊤ := by
    rw [s.measure_singleton]
    exact ENNReal.ofReal_lt_top
  have hs1 : IntegrableOn f {(1 : ℝ)} s.measure := by
    refine (integrableOn_const (C := f 1) hfin.ne).congr_fun
      (fun x hx => by rw [Set.mem_singleton_iff.mp hx]) (measurableSet_singleton 1)
  have hset : Set.Ici (1 : ℝ) = {(1 : ℝ)} ∪ Set.Ioi 1 := by
    ext x; simp [le_iff_eq_or_lt, eq_comm]
  rw [hset, integrableOn_union]
  exact ⟨fun h => h.2, fun h => ⟨hs1, h⟩⟩

private lemma setIntegral_Ici_one_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (s : StieltjesFunction ℝ) {f : ℝ → E}
    (hf : IntegrableOn f (Set.Ioi 1) s.measure) :
    ∫ v in Set.Ici (1 : ℝ), f v ∂s.measure =
      (s.measure {(1 : ℝ)}).toReal • f 1 + ∫ v in Set.Ioi (1 : ℝ), f v ∂s.measure := by
  have hdisj : Disjoint {(1 : ℝ)} (Set.Ioi 1) := Set.disjoint_singleton_left.mpr (by simp)
  have hfin : s.measure {(1 : ℝ)} < ⊤ := by
    rw [s.measure_singleton]
    exact ENNReal.ofReal_lt_top
  have hs1 : IntegrableOn f {(1 : ℝ)} s.measure := by
    refine (integrableOn_const (C := f 1) hfin.ne).congr_fun
      (fun x hx => by rw [Set.mem_singleton_iff.mp hx]) (measurableSet_singleton 1)
  have hset : Set.Ici (1 : ℝ) = {(1 : ℝ)} ∪ Set.Ioi 1 := by
    ext x; simp [le_iff_eq_or_lt, eq_comm]
  have h1_const : ∫ x in {(1 : ℝ)}, f x ∂s.measure = ∫ _ in {(1 : ℝ)}, f 1 ∂s.measure :=
    setIntegral_congr_fun (measurableSet_singleton 1)
      (fun x hx => by rw [Set.mem_singleton_iff.mp hx])
  have h1_eq : ∫ x in {(1 : ℝ)}, f x ∂s.measure = (s.measure {(1 : ℝ)}).toReal • f 1 := by
    rw [h1_const, setIntegral_const, Measure.real]
  rw [hset, setIntegral_union hdisj measurableSet_Ioi hs1 hf, h1_eq]

private lemma integrable_linear_bound_rpow {M : ℝ} {z : ℂ} (hz : 1 < z.re) :
    IntegrableOn (fun t : ℝ => (M * t) * t ^ (-z.re - 1)) (Set.Ioi 1) volume := by
  have hlin : IntegrableOn (fun t : ℝ => M * t ^ (-z.re)) (Set.Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re < -1) zero_lt_one).const_mul M
  refine hlin.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [mul_assoc, ← Real.rpow_one_add' ht0.le (by linarith : 1 + (-z.re - 1) ≠ 0)]
  ring

private lemma mellin_stieltjes_ibp (s : StieltjesFunction ℝ) {M : ℝ} (_hM : 0 ≤ M)
    (hbound : ∀ t ≥ (1 : ℝ), s t - s 1 ≤ M * t) {z : ℂ} (hz : 1 < z.re) :
    IntegrableOn (fun v : ℝ => (v : ℂ) ^ (-z)) (Set.Ici 1) s.measure ∧
    IntegrableOn (fun t : ℝ => ((s t - s 1 : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) (Set.Ioi 1) volume ∧
    ∫ v in Set.Ici (1 : ℝ), (v : ℂ) ^ (-z) ∂s.measure =
      ((s.measure {(1 : ℝ)}).toReal : ℂ) +
        z * ∫ t in Set.Ioi (1 : ℝ), ((s t - s 1 : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) ∂volume := by
  have := isLocallyFiniteMeasure_stieltjes s
  let μ : Measure ℝ := s.measure.restrict (Set.Ioi 1)
  let ν : Measure ℝ := volume.restrict (Set.Ioi 1)
  let F : ℝ × ℝ → ℂ := fun p => if p.1 ≤ p.2 then z * (p.2 : ℂ) ^ (-z - 1) else 0
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz; linarith
  have hF_meas : AEStronglyMeasurable F (μ.prod ν) := by
    have hm1 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} := measurableSet_le measurable_fst measurable_snd
    have hm2 : Measurable (fun p : ℝ × ℝ => z * (p.2 : ℂ) ^ (-z - 1)) :=
      (measurable_const.mul ((Complex.continuous_ofReal.measurable.comp measurable_snd).pow_const _))
    exact (Measurable.ite hm1 hm2 measurable_const).aestronglyMeasurable
  have hF_v : ∀ t : ℝ, 1 < t → Integrable (fun v => F (v, t)) μ ∧
      ∫ v, F (v, t) ∂μ = ((s t - s 1 : ℝ) : ℂ) * (z * (t : ℂ) ^ (-z - 1)) ∧
      ∫ v, ‖F (v, t)‖ ∂μ = (s t - s 1) * ‖z * (t : ℂ) ^ (-z - 1)‖ := by
    intro t ht
    have hset : (fun v => F (v, t)) = (Set.Iic t).indicator (fun _ => z * (t : ℂ) ^ (-z - 1)) := by
      ext v
      simp [F, Set.indicator_apply]
    have hμ_fin : μ (Set.Iic t) < ⊤ := by
      rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic, s.measure_Ioc]
      exact ENNReal.ofReal_lt_top
    have hμ_toReal : (μ (Set.Iic t)).toReal = s t - s 1 := by
      rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic, s.measure_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (s.mono ht.le))]
    refine ⟨?_, ?_, ?_⟩
    · rw [hset, integrable_indicator_iff measurableSet_Iic]
      exact integrableOn_const hμ_fin.ne
    · rw [hset, integral_indicator measurableSet_Iic, setIntegral_const, Measure.real, hμ_toReal,
        Complex.real_smul]
    · have hnorm : (fun v => ‖F (v, t)‖) =
          (Set.Iic t).indicator (fun _ => ‖z * (t : ℂ) ^ (-z - 1)‖) := by
        ext v
        by_cases hv : v ≤ t <;> simp [F, hv]
      rw [hnorm, integral_indicator measurableSet_Iic, setIntegral_const, Measure.real, hμ_toReal,
        smul_eq_mul]
  have h_int_t : IntegrableOn (fun t : ℝ => ((s t - s 1 : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))
      (Set.Ioi 1) volume := by
    refine Integrable.mono' (integrable_linear_bound_rpow (M := M) hz) ?_ ?_
    · have hm1 : Measurable (fun t : ℝ => ((s t - s 1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp ((s.mono.measurable).sub_const _)
      have hm2 : Measurable (fun t : ℝ => (t : ℂ) ^ (-z - 1)) :=
        Complex.continuous_ofReal.measurable.pow_const _
      exact (hm1.mul hm2).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hst : 0 ≤ s t - s 1 := sub_nonneg.mpr (s.mono ht.le)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hst,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_right (hbound t ht.le) (Real.rpow_nonneg ht0.le _)
  have h_norm_int : Integrable (fun t => ∫ v, ‖F (v, t)‖ ∂μ) ν := by
    have h_ae : (fun t => ∫ v, ‖F (v, t)‖ ∂μ) =ᵐ[ν]
        (fun t => (s t - s 1) * (‖z‖ * t ^ (-z.re - 1))) := by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      dsimp only
      rw [(hF_v t ht).2.2, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    refine (Integrable.congr ?_ h_ae.symm)
    refine Integrable.mono' ((integrable_linear_bound_rpow (M := M) hz).const_mul ‖z‖) ?_ ?_
    · exact (((s.mono.measurable.sub_const _).mul (measurable_const.mul
        (measurable_id.pow_const _)))).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hst : 0 ≤ s t - s 1 := sub_nonneg.mpr (s.mono ht.le)
      rw [Real.norm_of_nonneg (mul_nonneg hst (mul_nonneg (norm_nonneg z) (Real.rpow_nonneg ht0.le _)))]
      calc
        (s t - s 1) * (‖z‖ * t ^ (-z.re - 1))
          ≤ (M * t) * (‖z‖ * t ^ (-z.re - 1)) := by
            gcongr; exact hbound t ht.le
        _ = ‖z‖ * (M * t * t ^ (-z.re - 1)) := by ring
  have hF_int : Integrable F (μ.prod ν) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨?_, h_norm_int⟩
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => (hF_v t ht).1)
  have hF_t : ∀ v : ℝ, 1 < v → ∫ t, F (v, t) ∂ν = (v : ℂ) ^ (-z) := by
    intro v hv
    have hv0 : 0 < v := zero_lt_one.trans hv
    have hset : (fun t => F (v, t)) = (Set.Ici v).indicator (fun t => z * (t : ℂ) ^ (-z - 1)) := by
      ext t
      simp [F, Set.indicator_apply]
    have hinter : Set.Ici v ∩ Set.Ioi 1 = Set.Ici v :=
      Set.inter_eq_left.mpr (fun _ ht => hv.trans_le ht)
    rw [hset, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      hinter, integral_Ici_eq_integral_Ioi, integral_const_mul,
      integral_Ioi_cpow_of_lt (by simp; linarith) hv0]
    have hpow : -z - 1 + 1 = -z := by ring
    have hden : -z - 1 + 1 ≠ 0 := by
      rw [hpow]
      exact neg_ne_zero.mpr hz0
    rw [hpow]
    field_simp [hz0]
  have h_ae_v : (fun v => ∫ t, F (v, t) ∂ν) =ᵐ[μ] (fun v : ℝ => (v : ℂ) ^ (-z)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => hF_t v hv)
  have hint_v : IntegrableOn (fun v : ℝ => (v : ℂ) ^ (-z)) (Set.Ioi 1) s.measure :=
    hF_int.integral_prod_left.congr h_ae_v
  have hfub : ∫ v, ∫ t, F (v, t) ∂ν ∂μ = ∫ t, ∫ v, F (v, t) ∂μ ∂ν := by
    rw [← integral_prod _ hF_int, integral_prod_symm _ hF_int]
  have hLHS : ∫ v, ∫ t, F (v, t) ∂ν ∂μ = ∫ v in Set.Ioi 1, (v : ℂ) ^ (-z) ∂s.measure :=
    integral_congr_ae h_ae_v
  have hRHS : ∫ t, ∫ v, F (v, t) ∂μ ∂ν =
      z * ∫ t in Set.Ioi 1, ((s t - s 1 : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) ∂volume := by
    have h_ae_t : (fun t => ∫ v, F (v, t) ∂μ) =ᵐ[ν]
        (fun t => z * (((s t - s 1 : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))) := by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      dsimp only
      rw [(hF_v t ht).2.1]
      ring
    rw [integral_congr_ae h_ae_t, integral_const_mul]
  refine ⟨(integrableOn_Ici_one_iff_Ioi s _).mpr hint_v, h_int_t, ?_⟩
  rw [setIntegral_Ici_one_eq s hint_v, ← hLHS, hfub, hRHS, Complex.ofReal_one, Complex.one_cpow,
    Complex.real_smul, mul_one]

private lemma mellin_stieltjes_ibp_real (s : StieltjesFunction ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ t ≥ (1 : ℝ), s t - s 1 ≤ M * t) {x : ℝ} (hx : 1 < x) :
    IntegrableOn (fun v : ℝ => v ^ (-x)) (Set.Ici 1) s.measure ∧
    IntegrableOn (fun t : ℝ => (s t - s 1) * t ^ (-x - 1)) (Set.Ioi 1) volume ∧
    ∫ v in Set.Ici (1 : ℝ), v ^ (-x) ∂s.measure =
      (s.measure {(1 : ℝ)}).toReal +
        x * ∫ t in Set.Ioi (1 : ℝ), (s t - s 1) * t ^ (-x - 1) ∂volume := by
  have hx' : 1 < (x : ℂ).re := by simpa using hx
  obtain ⟨h1, h2, heq⟩ := mellin_stieltjes_ibp s hM hbound hx'
  have h1r : IntegrableOn (fun v : ℝ => v ^ (-x)) (Set.Ici 1) s.measure := by
    have h_eq : (fun v : ℝ => (v : ℂ) ^ (-(x : ℂ))) =ᵐ[s.measure.restrict (Set.Ici 1)]
        (fun v : ℝ => ((v ^ (-x) : ℝ) : ℂ)) := by
      refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun v hv => ?_)
      dsimp only
      rw [← Complex.ofReal_neg x, ← Complex.ofReal_cpow (zero_le_one.trans hv)]
    have hc : IntegrableOn (fun v : ℝ => ((v ^ (-x) : ℝ) : ℂ)) (Set.Ici 1) s.measure :=
      h1.congr h_eq
    exact hc.norm.mono' (measurable_id.pow_const (-x)).aestronglyMeasurable
      (Eventually.of_forall fun v => by simp [Real.norm_eq_abs])
  have h2r : IntegrableOn (fun t : ℝ => (s t - s 1) * t ^ (-x - 1)) (Set.Ioi 1) volume := by
    have h_eq : (fun t : ℝ => (((s t - s 1) * t ^ (-x - 1) : ℝ) : ℂ)) =ᵐ[volume.restrict (Set.Ioi 1)]
        (fun t : ℝ => ((s t - s 1 : ℝ) : ℂ) * (t : ℂ) ^ (-(x : ℂ) - 1)) := by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      dsimp only
      rw [Complex.ofReal_mul, show (-(x : ℂ) - 1) = ((-x - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_cpow (zero_le_one.trans ht.le)]
    exact Complex.reCLM.integrable_comp (h2.congr h_eq.symm)
  have hLHS : (∫ v in Set.Ici (1 : ℝ), (v : ℂ) ^ (-(x : ℂ)) ∂s.measure).re =
      ∫ v in Set.Ici (1 : ℝ), v ^ (-x) ∂s.measure := by
    have h_eq : (fun v : ℝ => (v : ℂ) ^ (-(x : ℂ))) =ᵐ[s.measure.restrict (Set.Ici 1)]
        (fun v : ℝ => ((v ^ (-x) : ℝ) : ℂ)) := by
      refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun v hv => ?_)
      dsimp only
      rw [← Complex.ofReal_neg x, ← Complex.ofReal_cpow (zero_le_one.trans hv)]
    have hre_int : ∫ v in Set.Ici (1 : ℝ), ((v ^ (-x) : ℝ) : ℂ) ∂s.measure =
        ((∫ v in Set.Ici (1 : ℝ), v ^ (-x) ∂s.measure : ℝ) : ℂ) := integral_ofReal
    rw [integral_congr_ae h_eq, hre_int, Complex.ofReal_re]
  have hRHS : (∫ t in Set.Ioi (1 : ℝ), ((s t - s 1 : ℝ) : ℂ) * (t : ℂ) ^ (-(x : ℂ) - 1) ∂volume).re =
      ∫ t in Set.Ioi (1 : ℝ), (s t - s 1) * t ^ (-x - 1) ∂volume := by
    have h_eq : (fun t : ℝ => ((s t - s 1 : ℝ) : ℂ) * (t : ℂ) ^ (-(x : ℂ) - 1)) =ᵐ[volume.restrict (Set.Ioi 1)]
        (fun t : ℝ => (((s t - s 1) * t ^ (-x - 1) : ℝ) : ℂ)) := by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      dsimp only
      rw [Complex.ofReal_mul, show (-(x : ℂ) - 1) = ((-x - 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (zero_le_one.trans ht.le)]
    have hre_int : ∫ t in Set.Ioi (1 : ℝ), (((s t - s 1) * t ^ (-x - 1) : ℝ) : ℂ) ∂volume =
        ((∫ t in Set.Ioi (1 : ℝ), (s t - s 1) * t ^ (-x - 1) ∂volume : ℝ) : ℂ) := integral_ofReal
    rw [integral_congr_ae h_eq, hre_int, Complex.ofReal_re]
  refine ⟨h1r, h2r, ?_⟩
  have hre := congrArg Complex.re heq
  rw [hLHS, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hRHS] at hre
  exact hre

private lemma stolz_norm_le {θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθπ : θ₀ < Real.pi / 2)
    {z : ℂ} (hzarg : |Complex.arg (z - 1)| ≤ θ₀) :
    ‖z - 1‖ ≤ (Real.cos θ₀)⁻¹ * (z.re - 1) := by
  have hcos_pos : 0 < Real.cos θ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθπ⟩
  have hcos_le : Real.cos θ₀ ≤ Real.cos (Complex.arg (z - 1)) := by
    rw [← Real.cos_abs (Complex.arg (z - 1))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hzarg
  have hre : ‖z - 1‖ * Real.cos (Complex.arg (z - 1)) = z.re - 1 := by
    simp [Complex.norm_mul_cos_arg (z - 1)]
  have h1 : ‖z - 1‖ * Real.cos θ₀ ≤ z.re - 1 := by
    calc
      ‖z - 1‖ * Real.cos θ₀ ≤ ‖z - 1‖ * Real.cos (Complex.arg (z - 1)) :=
        mul_le_mul_of_nonneg_left hcos_le (norm_nonneg _)
      _ = z.re - 1 := hre
  rw [inv_mul_eq_div, le_div_iff₀ hcos_pos]
  exact h1

private lemma linear_growth_of_eventually_div_le (s : StieltjesFunction ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hEv : ∀ᶠ v : ℝ in atTop, s v / v ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ (1 : ℝ), s t - s 1 ≤ M * t := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp hEv
  let R₀ := max R 1
  have hR₀1 : 1 ≤ R₀ := le_max_right R 1
  let M := B + max (-s 1) 0 + max (s R₀ - s 1) 0
  have hM_nonneg : 0 ≤ M := by positivity
  refine ⟨M, hM_nonneg, fun t ht => ?_⟩
  by_cases htR : t ≤ R₀
  · calc
      s t - s 1 ≤ s R₀ - s 1 := sub_le_sub_right (s.mono htR) _
      _ ≤ max (s R₀ - s 1) 0 := le_max_left _ _
      _ ≤ M := by linarith [le_max_right (-s 1) 0]
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * t := mul_le_mul_of_nonneg_left ht hM_nonneg
  · push Not at htR
    have htR' : R ≤ t := (le_max_left R 1).trans htR.le
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have h1 : s t ≤ B * t := (div_le_iff₀ ht0).mp (hR t htR')
    have h2 : -s 1 ≤ max (-s 1) 0 * t := by
      calc
        -s 1 ≤ max (-s 1) 0 := le_max_left _ _
        _ = max (-s 1) 0 * 1 := (mul_one _).symm
        _ ≤ max (-s 1) 0 * t := mul_le_mul_of_nonneg_left ht (le_max_right _ _)
    have h3 : 0 ≤ max (s R₀ - s 1) 0 * t := mul_nonneg (le_max_right _ _) ht0.le
    linarith

private lemma setIntegral_Ioi_split_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a R : ℝ} (haR : a ≤ R) (hf : IntegrableOn f (Set.Ioi a) volume) :
    ∫ t in Set.Ioi a, f t = (∫ t in Set.Ioc a R, f t) + ∫ t in Set.Ioi R, f t := by
  have hdisj : Disjoint (Set.Ioc a R) (Set.Ioi R) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 => not_lt_of_ge hx1.2 hx2
  have hunion : Set.Ioc a R ∪ Set.Ioi R = Set.Ioi a := Set.Ioc_union_Ioi_eq_Ioi haR
  rw [← hunion, setIntegral_union hdisj measurableSet_Ioi
    (hf.mono_set Set.Ioc_subset_Ioi_self) (hf.mono_set (Set.Ioi_subset_Ioi haR))]

private lemma korevaar_converse (s : StieltjesFunction ℝ) (A : ℝ)
    (hs : Tendsto (fun v : ℝ => s v / v) atTop (𝓝 A))
    (θ₀ : ℝ) (hθ₀ : 0 ≤ θ₀) (hθπ : θ₀ < Real.pi / 2) :
    Tendsto (fun z : ℂ => (z - 1) * ∫ v in Set.Ici (1 : ℝ), (v : ℂ) ^ (-z) ∂s.measure)
      (𝓝[{z : ℂ | 1 < z.re ∧ |Complex.arg (z - 1)| ≤ θ₀}] 1) (𝓝 (A : ℂ)) := by
  have hEv_B : ∀ᶠ v : ℝ in atTop, s v / v ≤ |A| + 1 := by
    filter_upwards [hs.eventually (Metric.ball_mem_nhds A zero_lt_one)] with v hv
    rw [Real.dist_eq] at hv
    linarith [(abs_lt.mp hv).2, le_abs_self A]
  obtain ⟨M, hM, hbound⟩ := linear_growth_of_eventually_div_le s (by positivity) hEv_B
  let C : ℝ := (Real.cos θ₀)⁻¹
  have hC_pos : 0 < C := inv_pos.mpr (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθπ⟩)
  let r : ℝ → ℝ := fun t => s t - s 1 - A * t
  have hr_tendsto : Tendsto (fun t : ℝ => r t / t) atTop (𝓝 0) := by
    have hsub : (fun t : ℝ => r t / t) =ᶠ[atTop] fun t => s t / t - s 1 / t - A := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [r]
      field_simp [ht.ne']
    have hlim : Tendsto (fun t : ℝ => s t / t - s 1 / t - A) atTop (𝓝 (A - 0 - A)) :=
      (hs.sub (tendsto_const_nhds.div_atTop tendsto_id)).sub tendsto_const_nhds
    simpa using hlim.congr' hsub.symm
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let c₀ : ℝ := (s.measure {(1 : ℝ)}).toReal
  let η : ℝ := ε / (16 * C + 1)
  have hη : 0 < η := by positivity
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hr_tendsto.eventually (Metric.ball_mem_nhds 0 hη))
  let R : ℝ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right R₀ 1
  have hr_tail : ∀ t ≥ R, |r t| ≤ η * t := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans_le (hR1.trans ht)
    have hball := hR₀ t ((le_max_left R₀ 1).trans ht)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht0] at hball
    exact ((div_lt_iff₀ ht0).mp hball).le
  let K_head : ℝ := (M + |A|) * R * (R - 1)
  have hK_head : 0 ≤ K_head := mul_nonneg (mul_nonneg (add_nonneg hM (abs_nonneg A)) (zero_le_one.trans hR1)) (sub_nonneg.mpr hR1)
  let denom : ℝ := |c₀| + |A| + 2 * K_head + 1
  have hdenom : 0 < denom := by positivity
  refine ⟨min (1 / 2) (ε / (4 * denom)), lt_min (by norm_num) (by positivity), fun {z} hz_mem hz_dist => ?_⟩
  rcases hz_mem with ⟨hzre, hzarg⟩
  rw [Complex.dist_eq] at hz_dist
  have hz_half : ‖z - 1‖ < 1 / 2 := lt_of_lt_of_le hz_dist (min_le_left _ _)
  have hz_eps : ‖z - 1‖ < ε / (4 * denom) := lt_of_lt_of_le hz_dist (min_le_right _ _)
  have hz_norm : ‖z‖ ≤ 2 := by
    calc
      ‖z‖ = ‖(z - 1) + 1‖ := by ring_nf
      _ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 / 2 + 1 := by rw [norm_one]; linarith
      _ ≤ 2 := by norm_num
  have hz_stolz : ‖z - 1‖ ≤ C * (z.re - 1) := stolz_norm_le hθ₀ hθπ hzarg
  obtain ⟨_, h_int_t, hibp⟩ := mellin_stieltjes_ibp s hM hbound hzre
  have h_cpow_int : IntegrableOn (fun t : ℝ => (A : ℂ) * (t : ℂ) ^ (-z)) (Set.Ioi 1) volume :=
    (integrableOn_Ioi_cpow_of_lt (by simpa using hzre) zero_lt_one).const_mul _
  have h_cpow_eq : ∀ t ∈ Set.Ioi (1 : ℝ),
      ((s t - s 1 : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
        (A : ℂ) * (t : ℂ) ^ (-z) + (r t : ℂ) * (t : ℂ) ^ (-z - 1) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    have hmul : (t : ℂ) * (t : ℂ) ^ (-z - 1) = (t : ℂ) ^ (-z) := by
      conv_lhs => arg 1; rw [← Complex.cpow_one (t : ℂ)]
      rw [← Complex.cpow_add _ _ ht0]
      congr 1
      ring
    calc
      ((s t - s 1 : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)
        = ((A * t + r t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
          dsimp only [r]; push_cast; ring
      _ = (A : ℂ) * ((t : ℂ) * (t : ℂ) ^ (-z - 1)) + (r t : ℂ) * (t : ℂ) ^ (-z - 1) := by
          push_cast; ring
      _ = (A : ℂ) * (t : ℂ) ^ (-z) + (r t : ℂ) * (t : ℂ) ^ (-z - 1) := by rw [hmul]
  have hr_int : IntegrableOn (fun t : ℝ => (r t : ℂ) * (t : ℂ) ^ (-z - 1)) (Set.Ioi 1) volume := by
    have hsub : (fun t : ℝ => (r t : ℂ) * (t : ℂ) ^ (-z - 1)) =ᵐ[volume.restrict (Set.Ioi (1 : ℝ))]
        fun t => ((s t - s 1 : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) - (A : ℂ) * (t : ℂ) ^ (-z) := by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      dsimp only
      rw [h_cpow_eq t ht]
      ring
    exact (h_int_t.sub h_cpow_int).congr hsub.symm
  have h_eval_cpow : ∫ t in Set.Ioi (1 : ℝ), (A : ℂ) * (t : ℂ) ^ (-z) ∂volume = (A : ℂ) / (z - 1) := by
    rw [integral_const_mul, integral_Ioi_cpow_of_lt (by simpa using hzre) zero_lt_one]
    have hz1 : z - 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp at this
      linarith
    have hpow : -z + 1 = -(z - 1) := by ring
    rw [hpow, Complex.ofReal_one, Complex.one_cpow]
    field_simp [hz1]
  have h_split_r : ∫ t in Set.Ioi (1 : ℝ), (r t : ℂ) * (t : ℂ) ^ (-z - 1) ∂volume =
      (∫ t in Set.Ioc 1 R, (r t : ℂ) * (t : ℂ) ^ (-z - 1) ∂volume) +
        ∫ t in Set.Ioi R, (r t : ℂ) * (t : ℂ) ^ (-z - 1) ∂volume :=
    setIntegral_Ioi_split_Ioc hR1 hr_int
  have h_head_norm : ‖∫ t in Set.Ioc 1 R, (r t : ℂ) * (t : ℂ) ^ (-z - 1) ∂volume‖ ≤ K_head := by
    have hle : ∀ t ∈ Set.Ioc (1 : ℝ) R, ‖(r t : ℂ) * (t : ℂ) ^ (-z - 1)‖ ≤ (M + |A|) * R := by
      intro t ht
      have ht1 : 1 ≤ t := ht.1.le
      have ht0 : 0 < t := zero_lt_one.trans ht.1
      have hr_le : |r t| ≤ (M + |A|) * R := by
        have hst_abs : |s t - s 1| ≤ M * t := by
          rw [abs_of_nonneg (sub_nonneg.mpr (s.mono ht1))]
          exact hbound t ht1
        calc
          |r t| = |(s t - s 1) - A * t| := rfl
          _ ≤ |s t - s 1| + |A * t| := abs_sub _ _
          _ ≤ M * t + |A| * t := by rw [abs_mul, abs_of_pos ht0]; linarith
          _ = (M + |A|) * t := by ring
          _ ≤ (M + |A|) * R := mul_le_mul_of_nonneg_left ht.2 (add_nonneg hM (abs_nonneg A))
      have hpow_le : t ^ (-z.re - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
      rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
      calc
        |r t| * t ^ (-z.re - 1) ≤ (M + |A|) * R * 1 :=
          mul_le_mul hr_le hpow_le (Real.rpow_nonneg ht0.le _) (mul_nonneg (add_nonneg hM (abs_nonneg A)) (zero_le_one.trans hR1))
        _ = (M + |A|) * R := mul_one _
    have hvol : volume (Set.Ioc (1 : ℝ) R) < ⊤ := measure_Ioc_lt_top
    have hres := norm_setIntegral_le_of_norm_le_const hvol hle
    simp only [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hR1)] at hres
    dsimp only [K_head]
    linarith
  have h_tail_norm : ‖∫ t in Set.Ioi R, (r t : ℂ) * (t : ℂ) ^ (-z - 1) ∂volume‖ ≤
      η / (z.re - 1) := by
    have h_dom : IntegrableOn (fun t : ℝ => η * t ^ (-z.re)) (Set.Ioi R) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re < -1) (zero_lt_one.trans_le hR1)).const_mul η
    have hle : ∀ᵐ t ∂(volume.restrict (Set.Ioi R)),
        ‖(r t : ℂ) * (t : ℂ) ^ (-z - 1)‖ ≤ η * t ^ (-z.re) := by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have htR : R ≤ t := ht.le
      have ht0 : 0 < t := zero_lt_one.trans_le (hR1.trans htR)
      rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
      calc
        |r t| * t ^ (-z.re - 1) ≤ (η * t) * t ^ (-z.re - 1) :=
          mul_le_mul_of_nonneg_right (hr_tail t htR) (Real.rpow_nonneg ht0.le _)
        _ = η * (t * t ^ (-z.re - 1)) := by ring
        _ = η * t ^ (-z.re) := by
          rw [← Real.rpow_one_add' ht0.le (by linarith : 1 + (-z.re - 1) ≠ 0)]
          congr 2
          ring
    have h1 := norm_integral_le_of_norm_le h_dom hle
    have h2 : ∫ t in Set.Ioi R, η * t ^ (-z.re) ∂volume = η * R ^ (1 - z.re) / (z.re - 1) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -z.re < -1) (zero_lt_one.trans_le hR1)]
      have hne1 : 1 - z.re ≠ 0 := by linarith
      have hne2 : z.re - 1 ≠ 0 := by linarith
      have hexp : -z.re + 1 = 1 - z.re := by ring
      rw [hexp]
      field_simp [hne1, hne2]
      ring
    have hRpow : R ^ (1 - z.re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
    have h3 : η * R ^ (1 - z.re) / (z.re - 1) ≤ η / (z.re - 1) :=
      div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left hRpow hη.le) (by linarith)
    exact h1.trans (h2.symm ▸ h3)
  have h_split_main :
      (z - 1) * ∫ v in Set.Ici (1 : ℝ), (v : ℂ) ^ (-z) ∂s.measure - (A : ℂ) =
        (z - 1) * (c₀ : ℂ) + (A : ℂ) * (z - 1) +
          (z - 1) * z * ((∫ t in Set.Ioc 1 R, (r t : ℂ) * (t : ℂ) ^ (-z - 1) ∂volume) +
            ∫ t in Set.Ioi R, (r t : ℂ) * (t : ℂ) ^ (-z - 1) ∂volume) := by
    have hz1 : z - 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp at this
      linarith
    have h_int_eq : ∫ t in Set.Ioi (1 : ℝ), ((s t - s 1 : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) ∂volume =
        (A : ℂ) / (z - 1) + ∫ t in Set.Ioi (1 : ℝ), (r t : ℂ) * (t : ℂ) ^ (-z - 1) ∂volume := by
      have h_ae : (fun t : ℝ => ((s t - s 1 : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) =ᵐ[volume.restrict (Set.Ioi 1)]
          fun t => (A : ℂ) * (t : ℂ) ^ (-z) + (r t : ℂ) * (t : ℂ) ^ (-z - 1) :=
        (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall h_cpow_eq)
      rw [integral_congr_ae h_ae, integral_add h_cpow_int hr_int, h_eval_cpow]
    rw [hibp, h_int_eq, h_split_r]
    change (z - 1) * ((c₀ : ℂ) + z * ((A : ℂ) / (z - 1) + _)) - (A : ℂ) = _
    have hAz : (z - 1) * (z * ((A : ℂ) / (z - 1))) - (A : ℂ) = (A : ℂ) * (z - 1) := by
      field_simp [hz1]
    calc
      (z - 1) * ((c₀ : ℂ) + z * ((A : ℂ) / (z - 1) +
          ((∫ t in Set.Ioc 1 R, (r t : ℂ) * (t : ℂ) ^ (-z - 1) ∂volume) +
            ∫ t in Set.Ioi R, (r t : ℂ) * (t : ℂ) ^ (-z - 1) ∂volume))) - (A : ℂ)
        = (z - 1) * (c₀ : ℂ) + ((z - 1) * (z * ((A : ℂ) / (z - 1))) - (A : ℂ)) +
            (z - 1) * z * ((∫ t in Set.Ioc 1 R, (r t : ℂ) * (t : ℂ) ^ (-z - 1) ∂volume) +
              ∫ t in Set.Ioi R, (r t : ℂ) * (t : ℂ) ^ (-z - 1) ∂volume) := by ring
      _ = _ := by rw [hAz]
  rw [Complex.dist_eq, h_split_main]
  have ht1 : ‖(z - 1) * (c₀ : ℂ)‖ ≤ ‖z - 1‖ * |c₀| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have ht2 : ‖(A : ℂ) * (z - 1)‖ ≤ |A| * ‖z - 1‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have ht3 : ‖(z - 1) * z * ∫ t in Set.Ioc 1 R, (r t : ℂ) * (t : ℂ) ^ (-z - 1) ∂volume‖ ≤
      ‖z - 1‖ * (2 * K_head) := by
    rw [norm_mul, norm_mul]
    calc
      ‖z - 1‖ * ‖z‖ * ‖∫ t in Set.Ioc 1 R, (r t : ℂ) * (t : ℂ) ^ (-z - 1) ∂volume‖
        ≤ ‖z - 1‖ * 2 * K_head := by gcongr
      _ = ‖z - 1‖ * (2 * K_head) := by ring
  have ht4 : ‖(z - 1) * z * ∫ t in Set.Ioi R, (r t : ℂ) * (t : ℂ) ^ (-z - 1) ∂volume‖ ≤
      2 * C * η := by
    rw [norm_mul, norm_mul]
    have hzre0 : 0 < z.re - 1 := by linarith
    calc
      ‖z - 1‖ * ‖z‖ * ‖∫ t in Set.Ioi R, (r t : ℂ) * (t : ℂ) ^ (-z - 1) ∂volume‖
        ≤ (C * (z.re - 1)) * 2 * (η / (z.re - 1)) := by gcongr
      _ = 2 * C * η := by field_simp [hzre0.ne']
  have h_sum123 : ‖z - 1‖ * |c₀| + |A| * ‖z - 1‖ + ‖z - 1‖ * (2 * K_head) < ε / 4 := by
    have heq : ‖z - 1‖ * |c₀| + |A| * ‖z - 1‖ + ‖z - 1‖ * (2 * K_head) =
        ‖z - 1‖ * (|c₀| + |A| + 2 * K_head) := by ring
    rw [heq]
    calc
      ‖z - 1‖ * (|c₀| + |A| + 2 * K_head)
        ≤ ‖z - 1‖ * denom := by gcongr; linarith
      _ < (ε / (4 * denom)) * denom := mul_lt_mul_of_pos_right hz_eps hdenom
      _ = ε / 4 := by field_simp [hdenom.ne']
  have h_tail_eps : 2 * C * η < ε / 4 := by
    dsimp only [η]
    have hpos : 0 < 16 * C + 1 := by positivity
    rw [mul_div_assoc', div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  calc
    ‖(z - 1) * (c₀ : ℂ) + (A : ℂ) * (z - 1) +
        (z - 1) * z * ((∫ t in Set.Ioc 1 R, (r t : ℂ) * (t : ℂ) ^ (-z - 1) ∂volume) +
          ∫ t in Set.Ioi R, (r t : ℂ) * (t : ℂ) ^ (-z - 1) ∂volume)‖
      ≤ ‖(z - 1) * (c₀ : ℂ)‖ + ‖(A : ℂ) * (z - 1)‖ +
          (‖(z - 1) * z * ∫ t in Set.Ioc 1 R, (r t : ℂ) * (t : ℂ) ^ (-z - 1) ∂volume‖ +
            ‖(z - 1) * z * ∫ t in Set.Ioi R, (r t : ℂ) * (t : ℂ) ^ (-z - 1) ∂volume‖) := by
        rw [mul_add]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ ‖z - 1‖ * |c₀| + |A| * ‖z - 1‖ + (‖z - 1‖ * (2 * K_head) + 2 * C * η) := by
        gcongr
    _ < ε / 4 + ε / 4 := by linarith
    _ < ε := by linarith

private lemma bounded_oscillation (s : StieltjesFunction ℝ) (c C : ℝ) (hc : 0 < c)
    (hEv : ∀ᶠ v : ℝ in atTop, c ≤ s v / v ∧ s v / v ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ),
      c - ε ≤ (x - 1) * ∫ v in Set.Ici (1 : ℝ), v ^ (-x) ∂s.measure ∧
        (x - 1) * ∫ v in Set.Ici (1 : ℝ), v ^ (-x) ∂s.measure ≤ C + ε := by
  have hcC : c ≤ C := by
    obtain ⟨_, hv⟩ := hEv.exists
    exact hv.1.trans hv.2
  have hC_nonneg : 0 ≤ C := hc.le.trans hcC
  obtain ⟨M, hM, hbound⟩ := linear_growth_of_eventually_div_le s hC_nonneg (hEv.mono fun _ h => h.2)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hEv
  let R : ℝ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right R₀ 1
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hs_bounds : ∀ t ≥ R, c * t ≤ s t ∧ s t ≤ C * t := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans_le (hR1.trans ht)
    have hdiv := hR₀ t ((le_max_left R₀ 1).trans ht)
    exact ⟨(le_div_iff₀ ht0).mp hdiv.1, (div_le_iff₀ ht0).mp hdiv.2⟩
  let c₀ : ℝ := (s.measure {(1 : ℝ)}).toReal
  let K_head : ℝ := M * R * (R - 1)
  have h_low_lim : Tendsto (fun x : ℝ =>
      x * c * R ^ (1 - x) - (x - 1) * |s 1| * R ^ (-x) - (x - 1) * x * K_head - |(x - 1) * c₀|)
      (𝓝[>] 1) (𝓝 c) := by
    have hc1 : Continuous fun x : ℝ =>
        x * c * R ^ (1 - x) - (x - 1) * |s 1| * R ^ (-x) - (x - 1) * x * K_head - |(x - 1) * c₀| := by
      fun_prop (disch := positivity)
    simpa using (hc1.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have h_high_lim : Tendsto (fun x : ℝ =>
      x * C * R ^ (1 - x) + (x - 1) * |s 1| * R ^ (-x) + (x - 1) * x * K_head + |(x - 1) * c₀|)
      (𝓝[>] 1) (𝓝 C) := by
    have hc2 : Continuous fun x : ℝ =>
        x * C * R ^ (1 - x) + (x - 1) * |s 1| * R ^ (-x) + (x - 1) * x * K_head + |(x - 1) * c₀| := by
      fun_prop (disch := positivity)
    simpa using (hc2.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  filter_upwards [self_mem_nhdsWithin,
    h_low_lim.eventually (Ioi_mem_nhds (by linarith : c - ε < c)),
    h_high_lim.eventually (Iio_mem_nhds (by linarith : C < C + ε))] with x hx1 hlow hhigh
  change 1 < x at hx1
  obtain ⟨_, h2, hibp⟩ := mellin_stieltjes_ibp_real s hM hbound hx1
  have hsplit := setIntegral_Ioi_split_Ioc hR1 h2
  have h_head_bound : |∫ t in Set.Ioc 1 R, (s t - s 1) * t ^ (-x - 1) ∂volume| ≤ K_head := by
    have hle : ∀ t ∈ Set.Ioc (1 : ℝ) R, ‖(s t - s 1) * t ^ (-x - 1)‖ ≤ M * R := by
      intro t ht
      have ht1 : 1 ≤ t := ht.1.le
      have ht0 : 0 < t := zero_lt_one.trans ht.1
      have hst : 0 ≤ s t - s 1 := sub_nonneg.mpr (s.mono ht1)
      have hpow : t ^ (-x - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
      rw [Real.norm_of_nonneg (mul_nonneg hst (Real.rpow_nonneg ht0.le _))]
      calc
        (s t - s 1) * t ^ (-x - 1) ≤ (M * t) * 1 :=
          mul_le_mul (hbound t ht1) hpow (Real.rpow_nonneg ht0.le _) (mul_nonneg hM ht0.le)
        _ ≤ M * R := by rw [mul_one]; exact mul_le_mul_of_nonneg_left ht.2 hM
    have hvol : volume (Set.Ioc (1 : ℝ) R) < ⊤ := measure_Ioc_lt_top
    have hres := norm_setIntegral_le_of_norm_le_const hvol hle
    simp only [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hR1),
      Real.norm_eq_abs] at hres
    dsimp only [K_head]
    linarith
  have h_int_rpow_1 : ∫ t in Set.Ioi R, t ^ (-x) ∂volume = R ^ (1 - x) / (x - 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -x < -1) hR_pos]
    have hexp : -x + 1 = 1 - x := by ring
    have hne1 : 1 - x ≠ 0 := by linarith
    have hne2 : x - 1 ≠ 0 := by linarith
    rw [hexp]
    field_simp [hne1, hne2]
    ring
  have h_int_rpow_2 : ∫ t in Set.Ioi R, t ^ (-x - 1) ∂volume = R ^ (-x) / x := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -x - 1 < -1) hR_pos]
    have hexp : -x - 1 + 1 = -x := by ring
    rw [hexp]
    ring
  have h_tail_low :
      c * R ^ (1 - x) / (x - 1) - |s 1| * R ^ (-x) / x ≤
        ∫ t in Set.Ioi R, (s t - s 1) * t ^ (-x - 1) ∂volume := by
    have h_low_int : IntegrableOn (fun t : ℝ => c * t ^ (-x) - |s 1| * t ^ (-x - 1)) (Set.Ioi R) volume :=
      ((integrableOn_Ioi_rpow_of_lt (by linarith : -x < -1) hR_pos).const_mul c).sub
        ((integrableOn_Ioi_rpow_of_lt (by linarith : -x - 1 < -1) hR_pos).const_mul |s 1|)
    have h_val : ∫ t in Set.Ioi R, c * t ^ (-x) - |s 1| * t ^ (-x - 1) ∂volume =
        c * R ^ (1 - x) / (x - 1) - |s 1| * R ^ (-x) / x := by
      rw [integral_sub ((integrableOn_Ioi_rpow_of_lt (by linarith : -x < -1) hR_pos).const_mul c)
          ((integrableOn_Ioi_rpow_of_lt (by linarith : -x - 1 < -1) hR_pos).const_mul |s 1|),
        integral_const_mul, integral_const_mul, h_int_rpow_1, h_int_rpow_2]
      ring
    rw [← h_val]
    refine integral_mono_ae h_low_int (h2.mono_set (Set.Ioi_subset_Ioi hR1)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := hR_pos.trans ht
    have hst := (hs_bounds t ht.le).1
    have hs1 : -|s 1| ≤ -s 1 := neg_le_neg (le_abs_self (s 1))
    have hpow : 0 ≤ t ^ (-x - 1) := Real.rpow_nonneg ht0.le _
    calc
      c * t ^ (-x) - |s 1| * t ^ (-x - 1)
        = c * (t * t ^ (-x - 1)) - |s 1| * t ^ (-x - 1) := by
          rw [← Real.rpow_one_add' ht0.le (by linarith : 1 + (-x - 1) ≠ 0)]
          congr 3; ring
      _ = (c * t - |s 1|) * t ^ (-x - 1) := by ring
      _ ≤ (s t - s 1) * t ^ (-x - 1) := mul_le_mul_of_nonneg_right (by linarith) hpow
  have h_tail_high :
      ∫ t in Set.Ioi R, (s t - s 1) * t ^ (-x - 1) ∂volume ≤
        C * R ^ (1 - x) / (x - 1) + |s 1| * R ^ (-x) / x := by
    have h_high_int : IntegrableOn (fun t : ℝ => C * t ^ (-x) + |s 1| * t ^ (-x - 1)) (Set.Ioi R) volume :=
      ((integrableOn_Ioi_rpow_of_lt (by linarith : -x < -1) hR_pos).const_mul C).add
        ((integrableOn_Ioi_rpow_of_lt (by linarith : -x - 1 < -1) hR_pos).const_mul |s 1|)
    have h_val : ∫ t in Set.Ioi R, C * t ^ (-x) + |s 1| * t ^ (-x - 1) ∂volume =
        C * R ^ (1 - x) / (x - 1) + |s 1| * R ^ (-x) / x := by
      rw [integral_add ((integrableOn_Ioi_rpow_of_lt (by linarith : -x < -1) hR_pos).const_mul C)
          ((integrableOn_Ioi_rpow_of_lt (by linarith : -x - 1 < -1) hR_pos).const_mul |s 1|),
        integral_const_mul, integral_const_mul, h_int_rpow_1, h_int_rpow_2]
      ring
    rw [← h_val]
    refine integral_mono_ae (h2.mono_set (Set.Ioi_subset_Ioi hR1)) h_high_int ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := hR_pos.trans ht
    have hst := (hs_bounds t ht.le).2
    have hs1 : -s 1 ≤ |s 1| := neg_le_abs (s 1)
    have hpow : 0 ≤ t ^ (-x - 1) := Real.rpow_nonneg ht0.le _
    calc
      (s t - s 1) * t ^ (-x - 1) ≤ (C * t + |s 1|) * t ^ (-x - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hpow
      _ = C * (t * t ^ (-x - 1)) + |s 1| * t ^ (-x - 1) := by ring
      _ = C * t ^ (-x) + |s 1| * t ^ (-x - 1) := by
          rw [← Real.rpow_one_add' ht0.le (by linarith : 1 + (-x - 1) ≠ 0)]
          congr 3; ring
  have h_pos_fac : 0 ≤ (x - 1) * x := mul_nonneg (by linarith) (by linarith)
  have hx0 : x ≠ 0 := by linarith
  have hx1_ne : x - 1 ≠ 0 := by linarith
  rw [hibp, mul_add, hsplit, mul_add]
  have h1 : (x - 1) * x * (c * R ^ (1 - x) / (x - 1) - |s 1| * R ^ (-x) / x) =
      x * c * R ^ (1 - x) - (x - 1) * |s 1| * R ^ (-x) := by
    field_simp [hx0, hx1_ne]
  have h2_eq : (x - 1) * x * (C * R ^ (1 - x) / (x - 1) + |s 1| * R ^ (-x) / x) =
      x * C * R ^ (1 - x) + (x - 1) * |s 1| * R ^ (-x) := by
    field_simp [hx0, hx1_ne]
  constructor
  · have hmul_low := mul_le_mul_of_nonneg_left h_tail_low h_pos_fac
    have hmul_head := abs_le.mp h_head_bound
    have hc₀_le := neg_abs_le ((x - 1) * c₀)
    linarith [mul_le_mul_of_nonneg_left hmul_head.1 h_pos_fac]
  · have hmul_high := mul_le_mul_of_nonneg_left h_tail_high h_pos_fac
    have hmul_head := abs_le.mp h_head_bound
    have hc₀_le := le_abs_self ((x - 1) * c₀)
    linarith [mul_le_mul_of_nonneg_left hmul_head.2 h_pos_fac]

noncomputable def oscPsi (t : ℝ) : ℝ :=
  (1 / 8 : ℝ) * Real.log (Real.log (max t 1 + Real.exp 2))

noncomputable def oscFun (t : ℝ) : ℝ :=
  max t 0 * (2 + (1 / 4 : ℝ) * Real.sin (oscPsi t))

lemma oscPsi_continuous : Continuous oscPsi := by
  unfold oscPsi
  refine continuous_const.mul (Continuous.log ?_ ?_)
  · refine Continuous.log ((continuous_id.max continuous_const).add continuous_const) ?_
    intro t
    have h1 : (0 : ℝ) < max t 1 + Real.exp 2 := by
      linarith [le_max_right t (1 : ℝ), Real.exp_pos (2 : ℝ)]
    exact h1.ne'
  · intro t
    have h1 : Real.exp 2 < max t 1 + Real.exp 2 := by
      linarith [le_max_right t (1 : ℝ)]
    have h2 : (2 : ℝ) < Real.log (max t 1 + Real.exp 2) := by
      calc
        (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ < Real.log (max t 1 + Real.exp 2) :=
          Real.log_lt_log (Real.exp_pos 2) h1
    linarith

lemma oscFun_continuous : Continuous oscFun := by
  unfold oscFun
  exact (continuous_id.max continuous_const).mul
    (continuous_const.add (continuous_const.mul (Real.continuous_sin.comp oscPsi_continuous)))

lemma osc_hasDerivAt_gt_one {t : ℝ} (ht1 : (1 : ℝ) < t) :
    let ψ0 : ℝ → ℝ := fun y => (1 / 8 : ℝ) * Real.log (Real.log (y + Real.exp 2))
    let d : ℝ :=
      1 * (2 + (1 / 4 : ℝ) * Real.sin (ψ0 t)) +
        t * ((1 / 4 : ℝ) * (Real.cos (ψ0 t) *
          ((1 / 8 : ℝ) * ((Real.log (t + Real.exp 2))⁻¹ * ((t + Real.exp 2)⁻¹ * 1)))))
    HasDerivAt oscFun d t ∧ 0 ≤ d := by
  intro ψ0 d
  have h_add_pos : 0 < t + Real.exp 2 := by linarith [Real.exp_pos (2 : ℝ)]
  have h_log_gt2 : 2 < Real.log (t + Real.exp 2) := by
    calc
      (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ < Real.log (t + Real.exp 2) := Real.log_lt_log (Real.exp_pos 2) (by linarith)
  have h_log_pos : 0 < Real.log (t + Real.exp 2) := by linarith
  have hd_add : HasDerivAt (fun y : ℝ => y + Real.exp 2) 1 t :=
    (hasDerivAt_id t).add_const (Real.exp 2)
  have hd_log1 : HasDerivAt (fun y : ℝ => Real.log (y + Real.exp 2))
      ((t + Real.exp 2)⁻¹ * 1) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log h_add_pos.ne').comp t hd_add
  have hd_log2 : HasDerivAt ψ0
      ((1 / 8 : ℝ) * ((Real.log (t + Real.exp 2))⁻¹ * ((t + Real.exp 2)⁻¹ * 1))) t := by
    simpa [Function.comp_def, ψ0] using
      ((Real.hasDerivAt_log h_log_pos.ne').comp t hd_log1).const_mul (1 / 8 : ℝ)
  have hd_sin : HasDerivAt (fun y : ℝ => 2 + (1 / 4 : ℝ) * Real.sin (ψ0 y))
      ((1 / 4 : ℝ) * (Real.cos (ψ0 t) *
        ((1 / 8 : ℝ) * ((Real.log (t + Real.exp 2))⁻¹ * ((t + Real.exp 2)⁻¹ * 1))))) t := by
    simpa [Function.comp_def] using
      (((Real.hasDerivAt_sin (ψ0 t)).comp t hd_log2).const_mul (1 / 4 : ℝ)).const_add 2
  have hd_prod : HasDerivAt (fun y : ℝ => y * (2 + (1 / 4 : ℝ) * Real.sin (ψ0 y))) d t :=
    (hasDerivAt_id t).mul hd_sin
  have h_ev : oscFun =ᶠ[𝓝 t] (fun y : ℝ => y * (2 + (1 / 4 : ℝ) * Real.sin (ψ0 y))) := by
    filter_upwards [eventually_gt_nhds ht1] with y hy
    have hy0 : 0 ≤ y := by linarith
    have hy1 : 1 ≤ y := hy.le
    simp [oscFun, oscPsi, ψ0, max_eq_left hy0, max_eq_left hy1]
  refine ⟨hd_prod.congr_of_eventuallyEq h_ev, ?_⟩
  have hsin : -1 ≤ Real.sin (ψ0 t) := Real.neg_one_le_sin _
  have hcos : |Real.cos (ψ0 t)| ≤ 1 := Real.abs_cos_le_one _
  have hfrac1 : t * (t + Real.exp 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h_add_pos]
    linarith [Real.exp_pos (2 : ℝ)]
  have hfrac1_nn : 0 ≤ t * (t + Real.exp 2)⁻¹ :=
    mul_nonneg (by linarith) (inv_nonneg.mpr h_add_pos.le)
  have hfrac2 : (Real.log (t + Real.exp 2))⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ h_log_pos (by norm_num)]
    linarith
  have hfrac2_nn : 0 ≤ (Real.log (t + Real.exp 2))⁻¹ :=
    inv_nonneg.mpr h_log_pos.le
  have hterm_abs :
      |t * ((1 / 4 : ℝ) * (Real.cos (ψ0 t) *
        ((1 / 8 : ℝ) * ((Real.log (t + Real.exp 2))⁻¹ * ((t + Real.exp 2)⁻¹ * 1)))))| ≤
        1 / 64 := by
    have hrew :
        t * ((1 / 4 : ℝ) * (Real.cos (ψ0 t) *
          ((1 / 8 : ℝ) * ((Real.log (t + Real.exp 2))⁻¹ * ((t + Real.exp 2)⁻¹ * 1))))) =
          (1 / 32 : ℝ) * Real.cos (ψ0 t) * (t * (t + Real.exp 2)⁻¹) *
            (Real.log (t + Real.exp 2))⁻¹ := by ring
    rw [hrew, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 32),
      abs_of_nonneg hfrac1_nn, abs_of_nonneg hfrac2_nn]
    calc
      (1 / 32 : ℝ) * |Real.cos (ψ0 t)| * (t * (t + Real.exp 2)⁻¹) *
          (Real.log (t + Real.exp 2))⁻¹
        ≤ (1 / 32 : ℝ) * 1 * 1 * (1 / 2) := by
          gcongr
      _ = 1 / 64 := by norm_num
  have hterm_lo := (abs_le.mp hterm_abs).1
  dsimp only [d]
  linarith

lemma oscFun_monotone : Monotone oscFun := by
  have h_ici1 : MonotoneOn oscFun (Set.Ici (1 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (1 : ℝ)) oscFun_continuous.continuousOn ?_ ?_
    · rw [interior_Ici]
      intro t ht
      exact (osc_hasDerivAt_gt_one ht).1.differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      obtain ⟨hd, hnn⟩ := osc_hasDerivAt_gt_one ht
      rw [hd.deriv]
      exact hnn
  have h_icc01 : MonotoneOn oscFun (Set.Icc (0 : ℝ) 1) := by
    intro a ha b hb hab
    have ha_psi : oscPsi a = (1 / 8 : ℝ) * Real.log (Real.log (1 + Real.exp 2)) := by
      simp [oscPsi, max_eq_right ha.2]
    have hb_psi : oscPsi b = (1 / 8 : ℝ) * Real.log (Real.log (1 + Real.exp 2)) := by
      simp [oscPsi, max_eq_right hb.2]
    have hcoeff_nn : 0 ≤ 2 + (1 / 4 : ℝ) * Real.sin ((1 / 8 : ℝ) * Real.log (Real.log (1 + Real.exp 2))) := by
      linarith [Real.neg_one_le_sin ((1 / 8 : ℝ) * Real.log (Real.log (1 + Real.exp 2)))]
    simp only [oscFun, max_eq_left ha.1, max_eq_left hb.1, ha_psi, hb_psi]
    exact mul_le_mul_of_nonneg_right hab hcoeff_nn
  intro a b hab
  by_cases hb0 : b ≤ 0
  · have ha0 : a ≤ 0 := hab.trans hb0
    simp [oscFun, max_eq_right ha0, max_eq_right hb0]
  · push Not at hb0
    by_cases ha0 : a ≤ 0
    · have ha_eq : oscFun a = 0 := by simp [oscFun, max_eq_right ha0]
      have hb_nn : 0 ≤ oscFun b := by
        unfold oscFun
        refine mul_nonneg (le_max_right b 0) ?_
        linarith [Real.neg_one_le_sin (oscPsi b)]
      linarith
    · push Not at ha0
      by_cases hb1 : b ≤ 1
      · exact h_icc01 ⟨ha0.le, hab.trans hb1⟩ ⟨hb0.le, hb1⟩ hab
      · push Not at hb1
        by_cases ha1 : a ≤ 1
        · have h1 := h_icc01 ⟨ha0.le, ha1⟩ ⟨zero_le_one, le_rfl⟩ ha1
          have h2 := h_ici1 (Set.mem_Ici.mpr (le_refl (1 : ℝ))) (Set.mem_Ici.mpr hb1.le) hb1.le
          exact h1.trans h2
        · push Not at ha1
          exact h_ici1 ha1.le hb1.le hab

noncomputable def oscStieltjes : StieltjesFunction ℝ where
  toFun := oscFun
  mono' := oscFun_monotone
  right_continuous' _ := oscFun_continuous.continuousAt.continuousWithinAt

lemma oscStieltjes_div_eq {v : ℝ} (hv : 1 ≤ v) :
    oscStieltjes v / v = 2 + (1 / 4 : ℝ) * Real.sin (oscPsi v) := by
  have hv0 : (0 : ℝ) < v := by linarith
  change oscFun v / v = _
  simp only [oscFun, max_eq_left hv0.le]
  field_simp [hv0.ne']

lemma oscStieltjes_bounds {v : ℝ} (hv : 1 ≤ v) :
    7 / 4 ≤ oscStieltjes v / v ∧ oscStieltjes v / v ≤ 9 / 4 := by
  rw [oscStieltjes_div_eq hv]
  constructor <;> linarith [Real.neg_one_le_sin (oscPsi v), Real.sin_le_one (oscPsi v)]

lemma exp_one_gt_two : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

lemma log_eight_lt_four : Real.log 8 < 4 := by
  have hexp4 : (8 : ℝ) < Real.exp 4 := by
    have h1 : (2 : ℝ) < Real.exp 1 := exp_one_gt_two
    calc
      (8 : ℝ) < 2 ^ 4 := by norm_num
      _ < (Real.exp 1) ^ 4 := by gcongr
      _ = Real.exp (4 * 1) := (Real.exp_nat_mul 1 4).symm
      _ = Real.exp 4 := by ring_nf
  calc
    Real.log 8 < Real.log (Real.exp 4) := Real.log_lt_log (by norm_num) hexp4
    _ = 4 := Real.log_exp 4

lemma log_nine_lt_four : Real.log 9 < 4 := by
  have hexp4 : (9 : ℝ) < Real.exp 4 := by
    have h1 : (2 : ℝ) < Real.exp 1 := exp_one_gt_two
    calc
      (9 : ℝ) < 2 ^ 4 := by norm_num
      _ < (Real.exp 1) ^ 4 := by gcongr
      _ = Real.exp (4 * 1) := (Real.exp_nat_mul 1 4).symm
      _ = Real.exp 4 := by ring_nf
  calc
    Real.log 9 < Real.log (Real.exp 4) := Real.log_lt_log (by norm_num) hexp4
    _ = 4 := Real.log_exp 4

lemma cos_ge_seven_tenths_of_abs_le_half {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    (7 / 10 : ℝ) ≤ Real.cos δ := by
  have hpi4 : (1 / 2 : ℝ) ≤ Real.pi / 4 := by linarith [Real.pi_gt_three]
  have hδ_pi : |δ| ≤ Real.pi / 4 := hδ.trans hpi4
  have h1 : Real.cos (Real.pi / 4) ≤ Real.cos δ := by
    rw [← Real.cos_abs δ]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg δ, hδ_pi.trans (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hδ_pi
  have hsqrt : (7 / 10 : ℝ) ≤ Real.sqrt 2 / 2 := by
    have hsq : (7 / 5 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  rw [Real.cos_pi_div_four] at h1
  exact hsqrt.trans h1

lemma osc_sin_window_even (k : ℕ) (hk : 1 ≤ k) :
    let U := Real.exp (8 * (2 * Real.pi * (k : ℝ) + Real.pi / 2))
    ∀ t : ℝ, Real.exp (U / 8) ≤ t → t ≤ Real.exp (8 * U) →
      (7 / 10 : ℝ) ≤ Real.sin (oscPsi t) := by
  intro U t hta htb
  have hθ : 2 * Real.pi * (k : ℝ) + Real.pi / 2 ≥ 5 * Real.pi / 2 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    nlinarith [Real.pi_pos]
  have hU_gt_16 : 16 < U := by
    have h2 : (16 : ℝ) < Real.exp 4 := by
      calc
        (16 : ℝ) = 2 ^ 4 := by norm_num
        _ < (Real.exp 1) ^ 4 := by gcongr; exact exp_one_gt_two
        _ = Real.exp (4 * 1) := (Real.exp_nat_mul 1 4).symm
        _ = Real.exp 4 := by ring_nf
    have hU4 : Real.exp 4 < U := by
      apply Real.exp_lt_exp.mpr
      linarith [Real.pi_gt_three]
    linarith
  have ht1 : 1 ≤ t := by
    have ha1 : 1 ≤ Real.exp (U / 8) := Real.one_le_exp (by linarith)
    linarith
  have hlogU : Real.log U = 8 * (2 * Real.pi * (k : ℝ) + Real.pi / 2) := by
    simp only [U, Real.log_exp]
  have h_low : (2 * Real.pi * (k : ℝ) + Real.pi / 2) - 1 / 2 ≤ oscPsi t := by
    have h_inner : U / 8 ≤ Real.log (t + Real.exp 2) := by
      calc
        U / 8 = Real.log (Real.exp (U / 8)) := (Real.log_exp _).symm
        _ ≤ Real.log (t + Real.exp 2) :=
          Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_pos (2 : ℝ)])
    have h_outer : Real.log (U / 8) ≤ Real.log (Real.log (t + Real.exp 2)) :=
      Real.log_le_log (by linarith) h_inner
    rw [Real.log_div (by linarith) (by norm_num), hlogU] at h_outer
    have hpsi : oscPsi t = (1 / 8 : ℝ) * Real.log (Real.log (t + Real.exp 2)) := by
      simp [oscPsi, max_eq_left ht1]
    linarith [log_eight_lt_four]
  have h_high : oscPsi t ≤ (2 * Real.pi * (k : ℝ) + Real.pi / 2) + 1 / 2 := by
    have hsum : t + Real.exp 2 ≤ Real.exp (9 * U) := by
      have h2exp : Real.exp 2 ≤ Real.exp (8 * U) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2le : (2 : ℝ) * Real.exp (8 * U) ≤ Real.exp 1 * Real.exp (8 * U) :=
        mul_le_mul_of_nonneg_right exp_one_gt_two.le (Real.exp_pos _).le
      calc
        t + Real.exp 2 ≤ Real.exp (8 * U) + Real.exp (8 * U) := by linarith
        _ = 2 * Real.exp (8 * U) := by ring
        _ ≤ Real.exp 1 * Real.exp (8 * U) := h2le
        _ = Real.exp (1 + 8 * U) := (Real.exp_add 1 (8 * U)).symm
        _ ≤ Real.exp (9 * U) := Real.exp_le_exp.mpr (by linarith)
    have h_inner : Real.log (t + Real.exp 2) ≤ 9 * U := by
      calc
        Real.log (t + Real.exp 2) ≤ Real.log (Real.exp (9 * U)) :=
          Real.log_le_log (by linarith [Real.exp_pos (2 : ℝ)]) hsum
        _ = 9 * U := Real.log_exp _
    have h_outer : Real.log (Real.log (t + Real.exp 2)) ≤ Real.log (9 * U) :=
      Real.log_le_log (by
        have h0 : 0 < Real.log (Real.exp 2) := by rw [Real.log_exp]; norm_num
        exact h0.trans_le (Real.log_le_log (Real.exp_pos 2) (by linarith))) h_inner
    rw [Real.log_mul (by norm_num) (by linarith), hlogU] at h_outer
    have hpsi : oscPsi t = (1 / 8 : ℝ) * Real.log (Real.log (t + Real.exp 2)) := by
      simp [oscPsi, max_eq_left ht1]
    linarith [log_nine_lt_four]
  let δ := oscPsi t - (2 * Real.pi * (k : ℝ) + Real.pi / 2)
  have hδ : |δ| ≤ 1 / 2 := abs_le.mpr ⟨by dsimp only [δ]; linarith, by dsimp only [δ]; linarith⟩
  have h_sin_eq : Real.sin (oscPsi t) = Real.cos δ := by
    have h_split : oscPsi t = (δ + Real.pi / 2) + k * (2 * Real.pi) := by
      dsimp only [δ]; ring
    rw [h_split, Real.sin_add_nat_mul_two_pi, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  rw [h_sin_eq]
  exact cos_ge_seven_tenths_of_abs_le_half hδ

lemma osc_sin_window_odd (k : ℕ) (hk : 1 ≤ k) :
    let V := Real.exp (8 * (2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2))
    ∀ t : ℝ, Real.exp (V / 8) ≤ t → t ≤ Real.exp (8 * V) →
      Real.sin (oscPsi t) ≤ -(7 / 10 : ℝ) := by
  intro V t hta htb
  have hθ : 2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2 ≥ 7 * Real.pi / 2 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    nlinarith [Real.pi_pos]
  have hV_gt_16 : 16 < V := by
    have h2 : (16 : ℝ) < Real.exp 4 := by
      calc
        (16 : ℝ) = 2 ^ 4 := by norm_num
        _ < (Real.exp 1) ^ 4 := by gcongr; exact exp_one_gt_two
        _ = Real.exp (4 * 1) := (Real.exp_nat_mul 1 4).symm
        _ = Real.exp 4 := by ring_nf
    have hV4 : Real.exp 4 < V := by
      apply Real.exp_lt_exp.mpr
      linarith [Real.pi_gt_three]
    linarith
  have ht1 : 1 ≤ t := by
    have ha1 : 1 ≤ Real.exp (V / 8) := Real.one_le_exp (by linarith)
    linarith
  have hlogV : Real.log V = 8 * (2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2) := by
    simp only [V, Real.log_exp]
  have h_low : (2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2) - 1 / 2 ≤ oscPsi t := by
    have h_inner : V / 8 ≤ Real.log (t + Real.exp 2) := by
      calc
        V / 8 = Real.log (Real.exp (V / 8)) := (Real.log_exp _).symm
        _ ≤ Real.log (t + Real.exp 2) :=
          Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_pos (2 : ℝ)])
    have h_outer : Real.log (V / 8) ≤ Real.log (Real.log (t + Real.exp 2)) :=
      Real.log_le_log (by linarith) h_inner
    rw [Real.log_div (by linarith) (by norm_num), hlogV] at h_outer
    have hpsi : oscPsi t = (1 / 8 : ℝ) * Real.log (Real.log (t + Real.exp 2)) := by
      simp [oscPsi, max_eq_left ht1]
    linarith [log_eight_lt_four]
  have h_high : oscPsi t ≤ (2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2) + 1 / 2 := by
    have hsum : t + Real.exp 2 ≤ Real.exp (9 * V) := by
      have h2exp : Real.exp 2 ≤ Real.exp (8 * V) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2le : (2 : ℝ) * Real.exp (8 * V) ≤ Real.exp 1 * Real.exp (8 * V) :=
        mul_le_mul_of_nonneg_right exp_one_gt_two.le (Real.exp_pos _).le
      calc
        t + Real.exp 2 ≤ Real.exp (8 * V) + Real.exp (8 * V) := by linarith
        _ = 2 * Real.exp (8 * V) := by ring
        _ ≤ Real.exp 1 * Real.exp (8 * V) := h2le
        _ = Real.exp (1 + 8 * V) := (Real.exp_add 1 (8 * V)).symm
        _ ≤ Real.exp (9 * V) := Real.exp_le_exp.mpr (by linarith)
    have h_inner : Real.log (t + Real.exp 2) ≤ 9 * V := by
      calc
        Real.log (t + Real.exp 2) ≤ Real.log (Real.exp (9 * V)) :=
          Real.log_le_log (by linarith [Real.exp_pos (2 : ℝ)]) hsum
        _ = 9 * V := Real.log_exp _
    have h_outer : Real.log (Real.log (t + Real.exp 2)) ≤ Real.log (9 * V) :=
      Real.log_le_log (by
        have h0 : 0 < Real.log (Real.exp 2) := by rw [Real.log_exp]; norm_num
        exact h0.trans_le (Real.log_le_log (Real.exp_pos 2) (by linarith))) h_inner
    rw [Real.log_mul (by norm_num) (by linarith), hlogV] at h_outer
    have hpsi : oscPsi t = (1 / 8 : ℝ) * Real.log (Real.log (t + Real.exp 2)) := by
      simp [oscPsi, max_eq_left ht1]
    linarith [log_nine_lt_four]
  let δ := oscPsi t - (2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2)
  have hδ : |δ| ≤ 1 / 2 := abs_le.mpr ⟨by dsimp only [δ]; linarith, by dsimp only [δ]; linarith⟩
  have h_sin_eq : Real.sin (oscPsi t) = -Real.cos δ := by
    have h_split : oscPsi t = ((δ + Real.pi / 2) + Real.pi) + k * (2 * Real.pi) := by
      dsimp only [δ]; ring
    rw [h_split, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_add,
      Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  rw [h_sin_eq]
  linarith [cos_ge_seven_tenths_of_abs_le_half hδ]

lemma osc_weight_bound {W : ℝ} (hW : 16 < W) :
    (87 / 100 : ℝ) ≤ (Real.exp (W / 8)) ^ (-(1 / W)) - (Real.exp (8 * W)) ^ (-(1 / W)) := by
  have hW0 : W ≠ 0 := by linarith
  have h1 : (Real.exp (W / 8)) ^ (-(1 / W)) = Real.exp (-(1 / 8 : ℝ)) := by
    rw [← Real.exp_mul]
    congr 1
    field_simp [hW0]
  have h2 : (Real.exp (8 * W)) ^ (-(1 / W)) = Real.exp (-8 : ℝ) := by
    rw [← Real.exp_mul]
    congr 1
    field_simp [hW0]
  have h_lo : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
  have h_hi : Real.exp (-8 : ℝ) ≤ 1 / 256 := by
    rw [Real.exp_neg]
    have h8 : (256 : ℝ) ≤ Real.exp 8 := by
      calc
        (256 : ℝ) = 2 ^ 8 := by norm_num
        _ ≤ (Real.exp 1) ^ 8 := by gcongr; exact exp_one_gt_two.le
        _ = Real.exp (8 * 1) := (Real.exp_nat_mul 1 8).symm
        _ = Real.exp 8 := by ring_nf
    calc
      (Real.exp 8)⁻¹ ≤ (256 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h8
      _ = 1 / 256 := by norm_num
  rw [h1, h2]
  linarith

lemma setIntegral_Ioc_rpow {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b) (hx : 1 < x) :
    ∫ t in Set.Ioc a b, t ^ (-x) ∂volume = (a ^ (1 - x) - b ^ (1 - x)) / (x - 1) := by
  have hb : 0 < b := ha.trans_le hab
  have h_int_a : IntegrableOn (fun t : ℝ => t ^ (-x)) (Set.Ioi a) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -x < -1) ha
  have h_int_b : IntegrableOn (fun t : ℝ => t ^ (-x)) (Set.Ioi b) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -x < -1) hb
  have h_int_ab : IntegrableOn (fun t : ℝ => t ^ (-x)) (Set.Ioc a b) volume :=
    h_int_a.mono_set Set.Ioc_subset_Ioi_self
  have hunion : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht
      rcases le_or_gt t b with htb | htb
      · exact Or.inl ⟨ht, htb⟩
      · exact Or.inr htb
    · rintro (⟨ht, _⟩ | htb)
      · exact ht
      · exact hab.trans_lt htb
  have hdisj : Disjoint (Set.Ioc a b) (Set.Ioi b) := Set.Ioc_disjoint_Ioi_same
  have hsplit : ∫ t in Set.Ioi a, t ^ (-x) ∂volume =
      ∫ t in Set.Ioc a b, t ^ (-x) ∂volume + ∫ t in Set.Ioi b, t ^ (-x) ∂volume := by
    rw [hunion]
    exact setIntegral_union hdisj measurableSet_Ioi h_int_ab h_int_b
  have hne1 : 1 - x ≠ 0 := by linarith
  have hne2 : x - 1 ≠ 0 := by linarith
  have hval_a : ∫ t in Set.Ioi a, t ^ (-x) ∂volume = a ^ (1 - x) / (x - 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -x < -1) ha]
    have hexp : -x + 1 = 1 - x := by ring
    rw [hexp]
    field_simp [hne1, hne2]
    ring
  have hval_b : ∫ t in Set.Ioi b, t ^ (-x) ∂volume = b ^ (1 - x) / (x - 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -x < -1) hb]
    have hexp : -x + 1 = 1 - x := by ring
    rw [hexp]
    field_simp [hne1, hne2]
    ring
  linarith [show a ^ (1 - x) / (x - 1) - b ^ (1 - x) / (x - 1) =
    (a ^ (1 - x) - b ^ (1 - x)) / (x - 1) by ring]

lemma osc_integral_Ioi_stieltjes {x : ℝ} (hx : 1 < x) :
    (x - 1) * ∫ v in Set.Ici (1 : ℝ), v ^ (-x) ∂oscStieltjes.measure =
      (x - 1) * x * ∫ t in Set.Ioi (1 : ℝ), oscStieltjes t * t ^ (-x - 1) ∂volume -
        (x - 1) * oscStieltjes 1 := by
  have hbound : ∀ t ≥ (1 : ℝ), oscStieltjes t - oscStieltjes 1 ≤ (9 / 4 : ℝ) * t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hb := oscStieltjes_bounds ht
    have hb1 := oscStieltjes_bounds (le_rfl : (1 : ℝ) ≤ 1)
    rw [div_one] at hb1
    have hst : oscStieltjes t ≤ (9 / 4 : ℝ) * t := by
      calc
        oscStieltjes t = (oscStieltjes t / t) * t := (div_mul_cancel₀ _ ht0.ne').symm
        _ ≤ (9 / 4 : ℝ) * t := mul_le_mul_of_nonneg_right hb.2 ht0.le
    linarith
  have hlin : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 1 ≤ t → |oscStieltjes t| ≤ M * t := by
    refine ⟨9 / 4, by norm_num, fun t ht => ?_⟩
    have ht0 : 0 < t := by linarith
    have hb := oscStieltjes_bounds ht
    have h1 : -(9 / 4 * t) ≤ oscStieltjes t := by
      have : (7 / 4 : ℝ) * t ≤ oscStieltjes t := by
        calc
          (7 / 4 : ℝ) * t ≤ (oscStieltjes t / t) * t :=
            mul_le_mul_of_nonneg_right hb.1 ht0.le
          _ = oscStieltjes t := div_mul_cancel₀ _ ht0.ne'
      linarith
    have h2 : oscStieltjes t ≤ (9 / 4 : ℝ) * t := by
      calc
        oscStieltjes t = (oscStieltjes t / t) * t := (div_mul_cancel₀ _ ht0.ne').symm
        _ ≤ (9 / 4 : ℝ) * t := mul_le_mul_of_nonneg_right hb.2 ht0.le
    exact abs_le.mpr ⟨h1, h2⟩
  obtain ⟨_, _, hibp⟩ := mellin_stieltjes_ibp_real oscStieltjes (by norm_num : (0 : ℝ) ≤ 9 / 4) hbound hx
  have hmeas1 : oscStieltjes.measure {(1 : ℝ)} = 0 := by
    rw [StieltjesFunction.measure_singleton]
    have hleft : Function.leftLim oscStieltjes 1 = oscStieltjes 1 :=
      (oscFun_continuous.continuousWithinAt (s := Set.Iic (1 : ℝ))).leftLim_eq
    rw [hleft, sub_self, ENNReal.ofReal_zero]
  have h_sub_int : IntegrableOn (fun t : ℝ => (oscStieltjes t - oscStieltjes 1) * t ^ (-x - 1))
      (Set.Ioi (1 : ℝ)) volume := by
    obtain ⟨M, hM, hbound⟩ := hlin
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -x < -1) zero_lt_one).const_mul M |>.add
      ((integrableOn_Ioi_rpow_of_lt (by linarith : -x - 1 < -1) zero_lt_one).const_mul
        |oscStieltjes 1|)).mono' ?_ ?_
    · refine ((oscStieltjes.mono.measurable.sub measurable_const).mul
        (measurable_id.pow_const (-x - 1))).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht1 : 1 ≤ t := ht.le
      have ht0 : 0 < t := by linarith
      have hpow : 0 ≤ t ^ (-x - 1) := Real.rpow_nonneg ht0.le _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow]
      calc
        |oscStieltjes t - oscStieltjes 1| * t ^ (-x - 1)
          ≤ (|oscStieltjes t| + |oscStieltjes 1|) * t ^ (-x - 1) :=
            mul_le_mul_of_nonneg_right (abs_sub _ _) hpow
        _ ≤ (M * t + |oscStieltjes 1|) * t ^ (-x - 1) :=
            mul_le_mul_of_nonneg_right (by linarith [hbound t ht1]) hpow
        _ = M * (t * t ^ (-x - 1)) + |oscStieltjes 1| * t ^ (-x - 1) := by ring
        _ = M * t ^ (-x) + |oscStieltjes 1| * t ^ (-x - 1) := by
            rw [← Real.rpow_one_add' ht0.le (by linarith : 1 + (-x - 1) ≠ 0)]
            congr 3; ring
  have h_s1_int : IntegrableOn (fun t : ℝ => oscStieltjes 1 * t ^ (-x - 1))
      (Set.Ioi (1 : ℝ)) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -x - 1 < -1) zero_lt_one).const_mul _
  have h_s_int : IntegrableOn (fun t : ℝ => oscStieltjes t * t ^ (-x - 1))
      (Set.Ioi (1 : ℝ)) volume := by
    have heq : (fun t : ℝ => oscStieltjes t * t ^ (-x - 1)) =
        (fun t : ℝ => (oscStieltjes t - oscStieltjes 1) * t ^ (-x - 1) +
          oscStieltjes 1 * t ^ (-x - 1)) := by
      ext t; ring
    rw [heq]
    exact h_sub_int.add h_s1_int
  have h_diff_eq :
      ∫ t in Set.Ioi (1 : ℝ), (oscStieltjes t - oscStieltjes 1) * t ^ (-x - 1) ∂volume =
        ∫ t in Set.Ioi (1 : ℝ), oscStieltjes t * t ^ (-x - 1) ∂volume -
          ∫ t in Set.Ioi (1 : ℝ), oscStieltjes 1 * t ^ (-x - 1) ∂volume := by
    have heq : (fun t : ℝ => (oscStieltjes t - oscStieltjes 1) * t ^ (-x - 1)) =
        (fun t : ℝ => oscStieltjes t * t ^ (-x - 1) - oscStieltjes 1 * t ^ (-x - 1)) := by
      ext t; ring
    rw [heq]
    exact integral_sub h_s_int h_s1_int
  have h_s1_val :
      ∫ t in Set.Ioi (1 : ℝ), oscStieltjes 1 * t ^ (-x - 1) ∂volume = oscStieltjes 1 / x := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -x - 1 < -1) zero_lt_one]
    have hexp : (-x - 1) + 1 = -x := by ring
    rw [hexp, Real.one_rpow]
    ring
  have hx0 : x ≠ 0 := by linarith
  rw [hibp, hmeas1, ENNReal.toReal_zero, zero_add, h_diff_eq, h_s1_val]
  field_simp [hx0]

lemma oscillatory_counterexample :
    ∃ (s : StieltjesFunction ℝ) (c C : ℝ),
      0 < c ∧
      (∀ᶠ v in atTop, c ≤ s v / v ∧ s v / v ≤ C) ∧
      liminf (fun v : ℝ => s v / v) atTop < limsup (fun v : ℝ => s v / v) atTop ∧
      ¬ ∃ L : ℂ,
        Tendsto (fun x : ℝ => ((x : ℂ) - 1) * ∫ v in Set.Ici (1 : ℝ), (v : ℂ) ^ (-(x : ℂ)) ∂s.measure)
          (𝓝[>] (1 : ℝ)) (𝓝 L) := by
  refine ⟨oscStieltjes, 7 / 4, 9 / 4, by norm_num, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
    exact oscStieltjes_bounds hv
  · have h_bounded_ge : atTop.IsBoundedUnder (· ≥ ·) (fun v : ℝ => oscStieltjes v / v) := by
      refine ⟨7 / 4, eventually_map.mpr ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
      exact (oscStieltjes_bounds hv).1
    have h_bounded_le : atTop.IsBoundedUnder (· ≤ ·) (fun v : ℝ => oscStieltjes v / v) := by
      refine ⟨9 / 4, eventually_map.mpr ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
      exact (oscStieltjes_bounds hv).2
    have h_liminf : liminf (fun v : ℝ => oscStieltjes v / v) atTop ≤ 7 / 4 := by
      refine liminf_le_of_le h_bounded_ge fun b hb => ?_
      rw [eventually_atTop] at hb
      obtain ⟨M, hM⟩ := hb
      let k : ℕ := Nat.ceil (max M 1) + 2
      let v : ℝ := Real.exp (Real.exp (8 * (2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2))) - Real.exp 2
      have harg_ge : max M 1 + Real.exp 2 ≤ 2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2 := by
        have hkM : max M 1 + 1 ≤ (k : ℝ) := by
          have : (Nat.ceil (max M 1) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : Nat.ceil (max M 1) + 1 ≤ k)
          linarith [Nat.le_ceil (max M 1)]
        have h1 : (1 : ℝ) ≤ max M 1 := le_max_right M 1
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hexp2 : Real.exp 2 < 9 := by
          have : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
          calc
            Real.exp 2 = Real.exp (2 * 1) := by ring_nf
            _ = (Real.exp 1) ^ 2 := Real.exp_nat_mul 1 2
            _ < 3 ^ 2 := by gcongr
            _ = 9 := by norm_num
        nlinarith
      have hv_ge : max M 1 ≤ v := by
        have harg_nn : 0 ≤ 2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2 := by positivity
        have h8 : Real.exp (Real.exp (8 * (2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2))) ≥
            8 * (2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2) + 2 := by
          have h_e : Real.exp (8 * (2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2)) ≥
              8 * (2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2) + 1 := by
            linarith [Real.add_one_le_exp (8 * (2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2))]
          linarith [Real.add_one_le_exp (Real.exp (8 * (2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2)))]
        dsimp only [v]
        linarith
      have hvM : M ≤ v := (le_max_left M 1).trans hv_ge
      have hv1 : 1 ≤ v := (le_max_right M 1).trans hv_ge
      have hpsi : oscPsi v = 2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2 := by
        have hv_add : v + Real.exp 2 = Real.exp (Real.exp (8 * (2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2))) := by
          dsimp only [v]; ring
        simp only [oscPsi, max_eq_left hv1, hv_add, Real.log_exp]
        ring
      have hsin : Real.sin (oscPsi v) = -1 := by
        rw [hpsi]
        have h_split : 2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2 =
            ((Real.pi / 2) + Real.pi) + k * (2 * Real.pi) := by ring
        rw [h_split, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
      have hval : oscStieltjes v / v = 7 / 4 := by
        rw [oscStieltjes_div_eq hv1, hsin]
        norm_num
      linarith [hM v hvM]
    have h_limsup : 9 / 4 ≤ limsup (fun v : ℝ => oscStieltjes v / v) atTop := by
      refine le_limsup_of_le h_bounded_le fun b hb => ?_
      rw [eventually_atTop] at hb
      obtain ⟨M, hM⟩ := hb
      let k : ℕ := Nat.ceil (max M 1) + 2
      let v : ℝ := Real.exp (Real.exp (8 * (2 * Real.pi * (k : ℝ) + Real.pi / 2))) - Real.exp 2
      have harg_ge : max M 1 + Real.exp 2 ≤ 2 * Real.pi * (k : ℝ) + Real.pi / 2 := by
        have hkM : max M 1 + 1 ≤ (k : ℝ) := by
          have : (Nat.ceil (max M 1) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : Nat.ceil (max M 1) + 1 ≤ k)
          linarith [Nat.le_ceil (max M 1)]
        have h1 : (1 : ℝ) ≤ max M 1 := le_max_right M 1
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hexp2 : Real.exp 2 < 9 := by
          have : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
          calc
            Real.exp 2 = Real.exp (2 * 1) := by ring_nf
            _ = (Real.exp 1) ^ 2 := Real.exp_nat_mul 1 2
            _ < 3 ^ 2 := by gcongr
            _ = 9 := by norm_num
        nlinarith
      have hv_ge : max M 1 ≤ v := by
        have harg_nn : 0 ≤ 2 * Real.pi * (k : ℝ) + Real.pi / 2 := by positivity
        have h8 : Real.exp (Real.exp (8 * (2 * Real.pi * (k : ℝ) + Real.pi / 2))) ≥
            8 * (2 * Real.pi * (k : ℝ) + Real.pi / 2) + 2 := by
          have h_e : Real.exp (8 * (2 * Real.pi * (k : ℝ) + Real.pi / 2)) ≥
              8 * (2 * Real.pi * (k : ℝ) + Real.pi / 2) + 1 := by
            linarith [Real.add_one_le_exp (8 * (2 * Real.pi * (k : ℝ) + Real.pi / 2))]
          linarith [Real.add_one_le_exp (Real.exp (8 * (2 * Real.pi * (k : ℝ) + Real.pi / 2)))]
        dsimp only [v]
        linarith
      have hvM : M ≤ v := (le_max_left M 1).trans hv_ge
      have hv1 : 1 ≤ v := (le_max_right M 1).trans hv_ge
      have hpsi : oscPsi v = 2 * Real.pi * (k : ℝ) + Real.pi / 2 := by
        have hv_add : v + Real.exp 2 = Real.exp (Real.exp (8 * (2 * Real.pi * (k : ℝ) + Real.pi / 2))) := by
          dsimp only [v]; ring
        simp only [oscPsi, max_eq_left hv1, hv_add, Real.log_exp]
        ring
      have hsin : Real.sin (oscPsi v) = 1 := by
        rw [hpsi]
        have h_split : 2 * Real.pi * (k : ℝ) + Real.pi / 2 =
            (Real.pi / 2) + k * (2 * Real.pi) := by ring
        rw [h_split, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
      have hval : oscStieltjes v / v = 9 / 4 := by
        rw [oscStieltjes_div_eq hv1, hsin]
        norm_num
      linarith [hM v hvM]
    linarith
  · rintro ⟨L, hL⟩
    let F : ℝ → ℝ := fun x => (x - 1) * ∫ v in Set.Ici (1 : ℝ), v ^ (-x) ∂oscStieltjes.measure
    have hF_re : Tendsto F (𝓝[>] (1 : ℝ)) (𝓝 L.re) := by
      have h_eq : (fun x : ℝ => (((F x : ℝ) : ℂ)).re) =ᶠ[𝓝[>] (1 : ℝ)]
          (fun x : ℝ => (((x : ℂ) - 1) * ∫ v in Set.Ici (1 : ℝ), (v : ℂ) ^ (-(x : ℂ)) ∂oscStieltjes.measure).re) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have h_int_eq : ∫ v in Set.Ici (1 : ℝ), (v : ℂ) ^ (-(x : ℂ)) ∂oscStieltjes.measure =
            ((∫ v in Set.Ici (1 : ℝ), v ^ (-x) ∂oscStieltjes.measure : ℝ) : ℂ) := by
          have h_congr : Set.EqOn (fun v : ℝ => (v : ℂ) ^ (-(x : ℂ)))
              (fun v : ℝ => ((v ^ (-x) : ℝ) : ℂ)) (Set.Ici (1 : ℝ)) := by
            intro v hv
            have hv0 : 0 ≤ v := le_trans zero_le_one hv
            dsimp only
            rw [← Complex.ofReal_neg x, ← Complex.ofReal_cpow hv0 (-x)]
          rw [setIntegral_congr_fun measurableSet_Ici h_congr]
          exact integral_ofReal
        rw [h_int_eq]
        simp [F]
      have h_comp := Complex.reCLM.continuous.continuousAt.tendsto.comp hL
      have h_simp : (Complex.reCLM ∘ fun x : ℝ =>
          ((x : ℂ) - 1) * ∫ v in Set.Ici (1 : ℝ), (v : ℂ) ^ (-(x : ℂ)) ∂oscStieltjes.measure) =
          (fun x : ℝ => (((x : ℂ) - 1) *
            ∫ v in Set.Ici (1 : ℝ), (v : ℂ) ^ (-(x : ℂ)) ∂oscStieltjes.measure).re) := rfl
      rw [h_simp] at h_comp
      exact (h_comp.congr' h_eq.symm).congr (fun x => by simp)
    let U : ℕ → ℝ := fun k => Real.exp (8 * (2 * Real.pi * (k : ℝ) + Real.pi / 2))
    let V : ℕ → ℝ := fun k => Real.exp (8 * (2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2))
    let x_even : ℕ → ℝ := fun k => 1 + 1 / U k
    let x_odd : ℕ → ℝ := fun k => 1 + 1 / V k
    have hU_tendsto : Tendsto U atTop atTop := by
      refine Real.tendsto_exp_atTop.comp ?_
      refine Tendsto.const_mul_atTop (by norm_num) ?_
      exact ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * Real.pi)).atTop_add
        tendsto_const_nhds)
    have hV_tendsto : Tendsto V atTop atTop := by
      refine Real.tendsto_exp_atTop.comp ?_
      refine Tendsto.const_mul_atTop (by norm_num) ?_
      exact ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * Real.pi)).atTop_add
        tendsto_const_nhds)
    have hx_even_tendsto : Tendsto x_even atTop (𝓝[>] (1 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun k => ?_⟩
      · simpa [x_even] using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hU_tendsto)
      · change 1 < 1 + 1 / U k
        have : 0 < 1 / U k := div_pos one_pos (Real.exp_pos _)
        linarith
    have hx_odd_tendsto : Tendsto x_odd atTop (𝓝[>] (1 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun k => ?_⟩
      · simpa [x_odd] using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hV_tendsto)
      · change 1 < 1 + 1 / V k
        have : 0 < 1 / V k := div_pos one_pos (Real.exp_pos _)
        linarith
    have h_even_bound : ∀ᶠ k in atTop, (205 / 100 : ℝ) ≤ F (x_even k) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      have hU_gt_16 : 16 < U k := by
        have h2 : (16 : ℝ) < Real.exp 4 := by
          calc
            (16 : ℝ) = 2 ^ 4 := by norm_num
            _ < (Real.exp 1) ^ 4 := by gcongr; exact exp_one_gt_two
            _ = Real.exp (4 * 1) := (Real.exp_nat_mul 1 4).symm
            _ = Real.exp 4 := by ring_nf
        have hU4 : Real.exp 4 < U k := Real.exp_lt_exp.mpr (by nlinarith [Real.pi_gt_three])
        linarith
      have hU_gt_100 : 100 < U k := by
        have h2 : (100 : ℝ) < Real.exp 7 := by
          calc
            (100 : ℝ) < 2 ^ 7 := by norm_num
            _ < (Real.exp 1) ^ 7 := by gcongr; exact exp_one_gt_two
            _ = Real.exp (7 * 1) := (Real.exp_nat_mul 1 7).symm
            _ = Real.exp 7 := by ring_nf
        have hU7 : Real.exp 7 < U k := Real.exp_lt_exp.mpr (by nlinarith [Real.pi_gt_three])
        linarith
      let x := x_even k
      have hx1 : 1 < x := by
        change 1 < 1 + 1 / U k
        linarith [div_pos one_pos (by linarith : 0 < U k)]
      have hx_sub : x - 1 = 1 / U k := by simp [x, x_even]
      have hx_sub_lt : x - 1 < 1 / 100 := by
        rw [hx_sub]
        exact one_div_lt_one_div_of_lt (by norm_num) hU_gt_100
      let a := Real.exp (U k / 8)
      let b := Real.exp (8 * U k)
      have ha1 : 1 ≤ a := Real.one_le_exp (by linarith)
      have ha_pos : 0 < a := Real.exp_pos _
      have hab : a ≤ b := Real.exp_le_exp.mpr (by linarith)
      have h_s1_abs : |oscStieltjes 1| ≤ 9 / 4 := by
        have hb1 := oscStieltjes_bounds (le_rfl : (1 : ℝ) ≤ 1)
        rw [div_one] at hb1
        exact abs_le.mpr ⟨by linarith, hb1.2⟩
      have h_s1_err : (x - 1) * oscStieltjes 1 ≤ 9 / 400 := by
        have h_pos_x1 : 0 ≤ x - 1 := by linarith
        calc
          (x - 1) * oscStieltjes 1 ≤ (x - 1) * (9 / 4) :=
            mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) h_s1_abs) h_pos_x1
          _ ≤ (1 / 100) * (9 / 4) := by gcongr
          _ = 9 / 400 := by norm_num
      have h_base_int : IntegrableOn (fun t : ℝ => (7 / 4 : ℝ) * t ^ (-x)) (Set.Ioi (1 : ℝ)) volume :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : -x < -1) zero_lt_one).const_mul _
      have h_win_int : IntegrableOn
          (Set.indicator (Set.Ioc a b) (fun t : ℝ => (17 / 40 : ℝ) * t ^ (-x))) (Set.Ioi (1 : ℝ)) volume := by
        rw [integrableOn_indicator_iff measurableSet_Ioc]
        refine IntegrableOn.mono_set ((integrableOn_Ioi_rpow_of_lt (by linarith : -x < -1) ha_pos).const_mul _)
          fun t ht => ?_
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi] at ht ⊢
        tauto
      have h_s_int : IntegrableOn (fun t : ℝ => oscStieltjes t * t ^ (-x - 1)) (Set.Ioi (1 : ℝ)) volume := by
        refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -x < -1) zero_lt_one).const_mul (9 / 4 : ℝ)).mono'
          ((oscStieltjes.mono.measurable.mul (measurable_id.pow_const (-x - 1))).aestronglyMeasurable) ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
        have ht1 : 1 ≤ t := ht.le
        have ht0 : 0 < t := by linarith
        have hpow : 0 ≤ t ^ (-x - 1) := Real.rpow_nonneg ht0.le _
        have hb := oscStieltjes_bounds ht1
        have h_st_nn : 0 ≤ oscStieltjes t := by
          have : 0 ≤ (7 / 4 : ℝ) * t := by linarith
          have h7 : (7 / 4 : ℝ) * t ≤ oscStieltjes t := by
            calc
              (7 / 4 : ℝ) * t ≤ (oscStieltjes t / t) * t := mul_le_mul_of_nonneg_right hb.1 ht0.le
              _ = oscStieltjes t := div_mul_cancel₀ _ ht0.ne'
          linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h_st_nn, abs_of_nonneg hpow]
        calc
          oscStieltjes t * t ^ (-x - 1) ≤ ((9 / 4 : ℝ) * t) * t ^ (-x - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ hpow
            calc
              oscStieltjes t = (oscStieltjes t / t) * t := (div_mul_cancel₀ _ ht0.ne').symm
              _ ≤ (9 / 4 : ℝ) * t := mul_le_mul_of_nonneg_right hb.2 ht0.le
          _ = (9 / 4 : ℝ) * (t * t ^ (-x - 1)) := by ring
          _ = (9 / 4 : ℝ) * t ^ (-x) := by
            rw [← Real.rpow_one_add' ht0.le (by linarith : 1 + (-x - 1) ≠ 0)]
            congr 3; ring
      have h_mono :
          ∫ t in Set.Ioi (1 : ℝ), ((7 / 4 : ℝ) * t ^ (-x) +
            Set.indicator (Set.Ioc a b) (fun t : ℝ => (17 / 40 : ℝ) * t ^ (-x)) t) ∂volume ≤
          ∫ t in Set.Ioi (1 : ℝ), oscStieltjes t * t ^ (-x - 1) ∂volume := by
        refine integral_mono_ae (h_base_int.add h_win_int) h_s_int ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
        have ht1 : 1 ≤ t := ht.le
        have ht0 : 0 < t := by linarith
        have hpow : 0 ≤ t ^ (-x - 1) := Real.rpow_nonneg ht0.le _
        have hpow_eq : t * t ^ (-x - 1) = t ^ (-x) := by
          rw [← Real.rpow_one_add' ht0.le (by linarith : 1 + (-x - 1) ≠ 0)]
          congr 2; ring
        by_cases hmem : t ∈ Set.Ioc a b
        · simp only [Set.indicator_of_mem hmem]
          have hsin := osc_sin_window_even k hk t hmem.1.le hmem.2
          have hs_lo : (87 / 40 : ℝ) * t ≤ oscStieltjes t := by
            have hd := oscStieltjes_div_eq ht1
            have hge : (87 / 40 : ℝ) ≤ oscStieltjes t / t := by linarith
            calc
              (87 / 40 : ℝ) * t ≤ (oscStieltjes t / t) * t := mul_le_mul_of_nonneg_right hge ht0.le
              _ = oscStieltjes t := div_mul_cancel₀ _ ht0.ne'
          calc
            (7 / 4 : ℝ) * t ^ (-x) + (17 / 40 : ℝ) * t ^ (-x)
              = (87 / 40 : ℝ) * t ^ (-x) := by ring
            _ = (87 / 40 : ℝ) * t * t ^ (-x - 1) := by rw [← hpow_eq]; ring
            _ ≤ oscStieltjes t * t ^ (-x - 1) := mul_le_mul_of_nonneg_right hs_lo hpow
        · simp only [Set.indicator_of_notMem hmem, add_zero]
          have hs_lo : (7 / 4 : ℝ) * t ≤ oscStieltjes t := by
            have hb := oscStieltjes_bounds ht1
            calc
              (7 / 4 : ℝ) * t ≤ (oscStieltjes t / t) * t := mul_le_mul_of_nonneg_right hb.1 ht0.le
              _ = oscStieltjes t := div_mul_cancel₀ _ ht0.ne'
          calc
            (7 / 4 : ℝ) * t ^ (-x) = (7 / 4 : ℝ) * t * t ^ (-x - 1) := by rw [← hpow_eq]; ring
            _ ≤ oscStieltjes t * t ^ (-x - 1) := mul_le_mul_of_nonneg_right hs_lo hpow
      have h_lhs_val :
          ∫ t in Set.Ioi (1 : ℝ), ((7 / 4 : ℝ) * t ^ (-x) +
            Set.indicator (Set.Ioc a b) (fun t : ℝ => (17 / 40 : ℝ) * t ^ (-x)) t) ∂volume =
          (7 / 4 : ℝ) / (x - 1) + (17 / 40 : ℝ) * ((a ^ (1 - x) - b ^ (1 - x)) / (x - 1)) := by
        rw [integral_add h_base_int h_win_int, integral_const_mul,
          integral_Ioi_rpow_of_lt (by linarith : -x < -1) zero_lt_one,
          setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi ha1)),
          integral_const_mul, setIntegral_Ioc_rpow ha_pos hab hx1, Real.one_rpow]
        ring
      have hw : (87 / 100 : ℝ) ≤ a ^ (1 - x) - b ^ (1 - x) := by
        have h1x : 1 - x = -(1 / U k) := by rw [← hx_sub]; ring
        rw [h1x]
        exact osc_weight_bound hU_gt_16
      have hF_eq := osc_integral_Ioi_stieltjes hx1
      have h_pos_fac : 0 ≤ (x - 1) * x := mul_nonneg (by linarith) (by linarith)
      have hx1_ne : x - 1 ≠ 0 := by linarith
      have h_mul : (x - 1) * x * ((7 / 4 : ℝ) / (x - 1) +
            (17 / 40 : ℝ) * ((a ^ (1 - x) - b ^ (1 - x)) / (x - 1))) =
          x * ((7 / 4 : ℝ) + (17 / 40 : ℝ) * (a ^ (1 - x) - b ^ (1 - x))) := by
        field_simp [hx1_ne]
      have h_ge_21 : (211 / 100 : ℝ) ≤ x * ((7 / 4 : ℝ) + (17 / 40 : ℝ) * (a ^ (1 - x) - b ^ (1 - x))) := by
        have h_inner : (211 / 100 : ℝ) ≤ (7 / 4 : ℝ) + (17 / 40 : ℝ) * (a ^ (1 - x) - b ^ (1 - x)) := by
          linarith
        nlinarith
      dsimp only [F]
      change (205 / 100 : ℝ) ≤ (x - 1) * ∫ v in Set.Ici (1 : ℝ), v ^ (-x) ∂oscStieltjes.measure
      rw [hF_eq]
      have := mul_le_mul_of_nonneg_left (h_lhs_val ▸ h_mono) h_pos_fac
      linarith
    have h_odd_bound : ∀ᶠ k in atTop, F (x_odd k) ≤ (195 / 100 : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      have hV_gt_16 : 16 < V k := by
        have h2 : (16 : ℝ) < Real.exp 4 := by
          calc
            (16 : ℝ) = 2 ^ 4 := by norm_num
            _ < (Real.exp 1) ^ 4 := by gcongr; exact exp_one_gt_two
            _ = Real.exp (4 * 1) := (Real.exp_nat_mul 1 4).symm
            _ = Real.exp 4 := by ring_nf
        have hV4 : Real.exp 4 < V k := Real.exp_lt_exp.mpr (by nlinarith [Real.pi_gt_three])
        linarith
      have hV_gt_100 : 100 < V k := by
        have h2 : (100 : ℝ) < Real.exp 7 := by
          calc
            (100 : ℝ) < 2 ^ 7 := by norm_num
            _ < (Real.exp 1) ^ 7 := by gcongr; exact exp_one_gt_two
            _ = Real.exp (7 * 1) := (Real.exp_nat_mul 1 7).symm
            _ = Real.exp 7 := by ring_nf
        have hV7 : Real.exp 7 < V k := Real.exp_lt_exp.mpr (by nlinarith [Real.pi_gt_three])
        linarith
      let x := x_odd k
      have hx1 : 1 < x := by
        change 1 < 1 + 1 / V k
        linarith [div_pos one_pos (by linarith : 0 < V k)]
      have hx_sub : x - 1 = 1 / V k := by simp [x, x_odd]
      have hx_sub_lt : x - 1 < 1 / 100 := by
        rw [hx_sub]
        exact one_div_lt_one_div_of_lt (by norm_num) hV_gt_100
      have hx_le : x ≤ 101 / 100 := by linarith
      let a := Real.exp (V k / 8)
      let b := Real.exp (8 * V k)
      have ha1 : 1 ≤ a := Real.one_le_exp (by linarith)
      have ha_pos : 0 < a := Real.exp_pos _
      have hab : a ≤ b := Real.exp_le_exp.mpr (by linarith)
      have h_s1_nn : 0 ≤ oscStieltjes 1 := by
        have hb1 := oscStieltjes_bounds (le_rfl : (1 : ℝ) ≤ 1)
        rw [div_one] at hb1
        linarith
      have h_s1_err : 0 ≤ (x - 1) * oscStieltjes 1 :=
        mul_nonneg (by linarith) h_s1_nn
      have h_base_int : IntegrableOn (fun t : ℝ => (9 / 4 : ℝ) * t ^ (-x)) (Set.Ioi (1 : ℝ)) volume :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : -x < -1) zero_lt_one).const_mul _
      have h_win_int : IntegrableOn
          (Set.indicator (Set.Ioc a b) (fun t : ℝ => (17 / 40 : ℝ) * t ^ (-x))) (Set.Ioi (1 : ℝ)) volume := by
        rw [integrableOn_indicator_iff measurableSet_Ioc]
        refine IntegrableOn.mono_set ((integrableOn_Ioi_rpow_of_lt (by linarith : -x < -1) ha_pos).const_mul _)
          fun t ht => ?_
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi] at ht ⊢
        tauto
      have h_s_int : IntegrableOn (fun t : ℝ => oscStieltjes t * t ^ (-x - 1)) (Set.Ioi (1 : ℝ)) volume := by
        refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -x < -1) zero_lt_one).const_mul (9 / 4 : ℝ)).mono'
          ((oscStieltjes.mono.measurable.mul (measurable_id.pow_const (-x - 1))).aestronglyMeasurable) ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
        have ht1 : 1 ≤ t := ht.le
        have ht0 : 0 < t := by linarith
        have hpow : 0 ≤ t ^ (-x - 1) := Real.rpow_nonneg ht0.le _
        have hb := oscStieltjes_bounds ht1
        have h_st_nn : 0 ≤ oscStieltjes t := by
          have : 0 ≤ (7 / 4 : ℝ) * t := by linarith
          have h7 : (7 / 4 : ℝ) * t ≤ oscStieltjes t := by
            calc
              (7 / 4 : ℝ) * t ≤ (oscStieltjes t / t) * t := mul_le_mul_of_nonneg_right hb.1 ht0.le
              _ = oscStieltjes t := div_mul_cancel₀ _ ht0.ne'
          linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h_st_nn, abs_of_nonneg hpow]
        calc
          oscStieltjes t * t ^ (-x - 1) ≤ ((9 / 4 : ℝ) * t) * t ^ (-x - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ hpow
            calc
              oscStieltjes t = (oscStieltjes t / t) * t := (div_mul_cancel₀ _ ht0.ne').symm
              _ ≤ (9 / 4 : ℝ) * t := mul_le_mul_of_nonneg_right hb.2 ht0.le
          _ = (9 / 4 : ℝ) * (t * t ^ (-x - 1)) := by ring
          _ = (9 / 4 : ℝ) * t ^ (-x) := by
            rw [← Real.rpow_one_add' ht0.le (by linarith : 1 + (-x - 1) ≠ 0)]
            congr 3; ring
      have h_mono :
          ∫ t in Set.Ioi (1 : ℝ), oscStieltjes t * t ^ (-x - 1) ∂volume ≤
          ∫ t in Set.Ioi (1 : ℝ), ((9 / 4 : ℝ) * t ^ (-x) -
            Set.indicator (Set.Ioc a b) (fun t : ℝ => (17 / 40 : ℝ) * t ^ (-x)) t) ∂volume := by
        refine integral_mono_ae h_s_int (h_base_int.sub h_win_int) ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
        have ht1 : 1 ≤ t := ht.le
        have ht0 : 0 < t := by linarith
        have hpow : 0 ≤ t ^ (-x - 1) := Real.rpow_nonneg ht0.le _
        have hpow_eq : t * t ^ (-x - 1) = t ^ (-x) := by
          rw [← Real.rpow_one_add' ht0.le (by linarith : 1 + (-x - 1) ≠ 0)]
          congr 2; ring
        by_cases hmem : t ∈ Set.Ioc a b
        · simp only [Set.indicator_of_mem hmem]
          have hsin := osc_sin_window_odd k hk t hmem.1.le hmem.2
          have hs_hi : oscStieltjes t ≤ (73 / 40 : ℝ) * t := by
            have hd := oscStieltjes_div_eq ht1
            have hle : oscStieltjes t / t ≤ (73 / 40 : ℝ) := by linarith
            calc
              oscStieltjes t = (oscStieltjes t / t) * t := (div_mul_cancel₀ _ ht0.ne').symm
              _ ≤ (73 / 40 : ℝ) * t := mul_le_mul_of_nonneg_right hle ht0.le
          calc
            oscStieltjes t * t ^ (-x - 1) ≤ (73 / 40 : ℝ) * t * t ^ (-x - 1) :=
              mul_le_mul_of_nonneg_right hs_hi hpow
            _ = (73 / 40 : ℝ) * t ^ (-x) := by rw [← hpow_eq]; ring
            _ = (9 / 4 : ℝ) * t ^ (-x) - (17 / 40 : ℝ) * t ^ (-x) := by ring
        · simp only [Set.indicator_of_notMem hmem, sub_zero]
          have hs_hi : oscStieltjes t ≤ (9 / 4 : ℝ) * t := by
            have hb := oscStieltjes_bounds ht1
            calc
              oscStieltjes t = (oscStieltjes t / t) * t := (div_mul_cancel₀ _ ht0.ne').symm
              _ ≤ (9 / 4 : ℝ) * t := mul_le_mul_of_nonneg_right hb.2 ht0.le
          calc
            oscStieltjes t * t ^ (-x - 1) ≤ (9 / 4 : ℝ) * t * t ^ (-x - 1) :=
              mul_le_mul_of_nonneg_right hs_hi hpow
            _ = (9 / 4 : ℝ) * t ^ (-x) := by rw [← hpow_eq]; ring
      have h_rhs_val :
          ∫ t in Set.Ioi (1 : ℝ), ((9 / 4 : ℝ) * t ^ (-x) -
            Set.indicator (Set.Ioc a b) (fun t : ℝ => (17 / 40 : ℝ) * t ^ (-x)) t) ∂volume =
          (9 / 4 : ℝ) / (x - 1) - (17 / 40 : ℝ) * ((a ^ (1 - x) - b ^ (1 - x)) / (x - 1)) := by
        rw [integral_sub h_base_int h_win_int, integral_const_mul,
          integral_Ioi_rpow_of_lt (by linarith : -x < -1) zero_lt_one,
          setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi ha1)),
          integral_const_mul, setIntegral_Ioc_rpow ha_pos hab hx1, Real.one_rpow]
        ring
      have hw : (87 / 100 : ℝ) ≤ a ^ (1 - x) - b ^ (1 - x) := by
        have h1x : 1 - x = -(1 / V k) := by rw [← hx_sub]; ring
        rw [h1x]
        exact osc_weight_bound hV_gt_16
      have hF_eq := osc_integral_Ioi_stieltjes hx1
      have h_pos_fac : 0 ≤ (x - 1) * x := mul_nonneg (by linarith) (by linarith)
      have hx1_ne : x - 1 ≠ 0 := by linarith
      have h_mul : (x - 1) * x * ((9 / 4 : ℝ) / (x - 1) -
            (17 / 40 : ℝ) * ((a ^ (1 - x) - b ^ (1 - x)) / (x - 1))) =
          x * ((9 / 4 : ℝ) - (17 / 40 : ℝ) * (a ^ (1 - x) - b ^ (1 - x))) := by
        field_simp [hx1_ne]
      have h_le_191 : x * ((9 / 4 : ℝ) - (17 / 40 : ℝ) * (a ^ (1 - x) - b ^ (1 - x))) ≤ 191 / 100 := by
        have h_inner : (9 / 4 : ℝ) - (17 / 40 : ℝ) * (a ^ (1 - x) - b ^ (1 - x)) ≤ 189 / 100 := by
          linarith
        have h_inner_nn : 0 ≤ (9 / 4 : ℝ) - (17 / 40 : ℝ) * (a ^ (1 - x) - b ^ (1 - x)) := by
          have : a ^ (1 - x) - b ^ (1 - x) ≤ a ^ (1 - x) := by
            linarith [Real.rpow_nonneg (Real.exp_pos (8 * V k)).le (1 - x)]
          have : a ^ (1 - x) ≤ 1 := by
            have : (1 - x) ≤ 0 := by linarith
            exact Real.rpow_le_one_of_one_le_of_nonpos ha1 this
          linarith
        calc
          x * ((9 / 4 : ℝ) - (17 / 40 : ℝ) * (a ^ (1 - x) - b ^ (1 - x)))
            ≤ (101 / 100 : ℝ) * (189 / 100) := by gcongr
          _ ≤ 191 / 100 := by norm_num
      dsimp only [F]
      change (x - 1) * ∫ v in Set.Ici (1 : ℝ), v ^ (-x) ∂oscStieltjes.measure ≤ (195 / 100 : ℝ)
      rw [hF_eq]
      have := mul_le_mul_of_nonneg_left (h_rhs_val ▸ h_mono) h_pos_fac
      linarith
    have h_lim_ge : (205 / 100 : ℝ) ≤ L.re :=
      ge_of_tendsto (hF_re.comp hx_even_tendsto) h_even_bound
    have h_lim_le : L.re ≤ (195 / 100 : ℝ) :=
      le_of_tendsto (hF_re.comp hx_odd_tendsto) h_odd_bound
    linarith

end OMA.P376176

open OMA.S_mo_376176 OMA.P376176 in
theorem OMA.solution : type_of% @OMA.S_mo_376176.main :=
  ⟨korevaar_converse, bounded_oscillation, oscillatory_counterexample⟩
