import OMAStatements.S_mo_232000

open MeasureTheory
open OMA.S_mo_232000

namespace OMA.P_mo_232000

section Part1

private lemma solidTriangle_subset_closedBall : solidTriangle ⊆ Metric.closedBall (0 : ℂ) 1 := by
  intro z hz
  rcases hz with ⟨hre0, hre1, him⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  have him2 : z.im ^ 2 ≤ (9 / 25 : ℝ) * (1 - z.re) ^ 2 := by
    have h1 : |z.im| ^ 2 ≤ ((3 / 5 : ℝ) * (1 - z.re)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) him 2
    rw [sq_abs] at h1
    linarith
  have hsq : ‖z‖ ^ 2 ≤ 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg z]

private lemma solidTriangle_inter_sphere : solidTriangle ∩ Metric.sphere (0 : ℂ) 1 = {1} := by
  ext z
  simp only [Set.mem_inter_iff, Metric.mem_sphere, dist_zero_right, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hre0, hre1, him⟩, hnorm⟩
    have him2 : z.im ^ 2 ≤ (9 / 25 : ℝ) * (1 - z.re) ^ 2 := by
      have h1 : |z.im| ^ 2 ≤ ((3 / 5 : ℝ) * (1 - z.re)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) him 2
      rw [sq_abs] at h1
      linarith
    have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) hnorm
      rw [Complex.sq_norm, Complex.normSq_apply] at h
      linarith
    have hre_eq : z.re = 1 := by nlinarith
    have him_eq : z.im = 0 := by nlinarith
    exact Complex.ext hre_eq him_eq
  · rintro rfl
    refine ⟨⟨by norm_num, le_rfl, by norm_num⟩, by norm_num⟩

private lemma isClosed_solidTriangle : IsClosed solidTriangle := by
  have h1 : IsClosed {z : ℂ | 0 ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
  have h2 : IsClosed {z : ℂ | z.re ≤ 1} := isClosed_le Complex.continuous_re continuous_const
  have h3 : IsClosed {z : ℂ | |z.im| ≤ (3 / 5 : ℝ) * (1 - z.re)} :=
    isClosed_le (continuous_abs.comp Complex.continuous_im)
      (continuous_const.mul (continuous_const.sub Complex.continuous_re))
  exact h1.inter (h2.inter h3)

private lemma isOpen_E0 : IsOpen (unitDisk \ solidTriangle) :=
  Metric.isOpen_ball.sdiff isClosed_solidTriangle

private noncomputable def fSeq (n : ℕ) (z : ℂ) : ℂ :=
  ((1 / Real.sqrt Real.pi : ℝ) : ℂ) * Complex.exp ((n : ℂ) * (((1 - z) ^ 3)⁻¹ - 10))

private lemma fSeq_differentiableOn (n : ℕ) : DifferentiableOn ℂ (fSeq n) unitDisk := by
  intro z hz
  have hne : 1 - z ≠ 0 := by
    intro h0
    have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
    simp only [unitDisk, Metric.mem_ball, dist_zero_right, hz1, norm_one, lt_self_iff_false] at hz
  have hpow_ne : (1 - z) ^ 3 ≠ 0 := pow_ne_zero 3 hne
  have hd : DifferentiableAt ℂ (fSeq n) z := by
    unfold fSeq
    refine DifferentiableAt.const_mul ?_ _
    refine DifferentiableAt.cexp ?_
    refine DifferentiableAt.const_mul ?_ _
    refine DifferentiableAt.sub ?_ (differentiableAt_const _)
    refine DifferentiableAt.inv ?_ hpow_ne
    exact ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).pow 3
  exact hd.differentiableWithinAt

private lemma re_inv_cube_sub_ten_le_zero {z : ℂ} (hz : z ∈ unitDisk \ solidTriangle) :
    (((1 - z) ^ 3)⁻¹ - 10).re ≤ 0 := by
  rcases hz with ⟨hzD, hzT⟩
  simp only [unitDisk, Metric.mem_ball, dist_zero_right] at hzD
  set u : ℝ := 1 - z.re
  set y : ℝ := z.im
  have hzre_lt : z.re < 1 := lt_of_le_of_lt (Complex.re_le_norm z) hzD
  have hu_pos : 0 < u := by linarith
  have hnormSq : Complex.normSq (1 - z) = u ^ 2 + y ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    dsimp only [u, y]
    ring
  have hnormSq_pos : 0 < u ^ 2 + y ^ 2 := by nlinarith
  have hre_cube : ((1 - z) ^ 3).re = u * (u ^ 2 - 3 * y ^ 2) := by
    have hre1 : (1 - z).re = u := by simp [u]
    have him1 : (1 - z).im = -y := by simp [y]
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, hre1, him1]
    ring
  have hre_inv : (((1 - z) ^ 3)⁻¹).re = u * (u ^ 2 - 3 * y ^ 2) / (u ^ 2 + y ^ 2) ^ 3 := by
    rw [Complex.inv_re, map_pow, hnormSq, hre_cube]
  rw [Complex.sub_re, show (10 : ℂ).re = 10 from rfl, hre_inv]
  by_cases hre0 : z.re < 0
  · have hu_gt1 : 1 < u := by linarith
    have hden_pos : 0 < (u ^ 2 + y ^ 2) ^ 3 := by positivity
    have hnum_le : u * (u ^ 2 - 3 * y ^ 2) ≤ (u ^ 2 + y ^ 2) ^ 3 := by
      have hu2 : 1 ≤ u ^ 2 := by nlinarith
      have hu3 : 1 ≤ u ^ 3 := by nlinarith
      have h1 : u ^ 3 ≤ u ^ 6 := by nlinarith
      have h2 : u ^ 6 ≤ (u ^ 2 + y ^ 2) ^ 3 := by
        have hbase : u ^ 2 ≤ u ^ 2 + y ^ 2 := by nlinarith
        have hpow : (u ^ 2) ^ 3 ≤ (u ^ 2 + y ^ 2) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hbase 3
        linarith
      nlinarith
    have hle1 : u * (u ^ 2 - 3 * y ^ 2) / (u ^ 2 + y ^ 2) ^ 3 ≤ 1 :=
      (div_le_one hden_pos).mpr hnum_le
    linarith
  · have hre0' : 0 ≤ z.re := not_lt.mp hre0
    have hy_gt : (3 / 5 : ℝ) * u < |y| := by
      by_contra hle
      exact hzT ⟨hre0', le_of_lt hzre_lt, not_lt.mp hle⟩
    have hy2 : (9 / 25 : ℝ) * u ^ 2 < y ^ 2 := by
      have h1 : ((3 / 5 : ℝ) * u) ^ 2 < |y| ^ 2 :=
        pow_lt_pow_left₀ hy_gt (by positivity) (by norm_num)
      rw [sq_abs] at h1
      linarith
    have hnum_neg : u * (u ^ 2 - 3 * y ^ 2) < 0 := by nlinarith
    have hden_pos : 0 < (u ^ 2 + y ^ 2) ^ 3 := by positivity
    have hdiv_neg : u * (u ^ 2 - 3 * y ^ 2) / (u ^ 2 + y ^ 2) ^ 3 < 0 :=
      div_neg_of_neg_of_pos hnum_neg hden_pos
    linarith

private lemma fSeq_norm_sq_le (n : ℕ) {z : ℂ} (hz : z ∈ unitDisk \ solidTriangle) :
    ‖fSeq n z‖ ^ 2 ≤ 1 / Real.pi := by
  have hre : ((n : ℂ) * (((1 - z) ^ 3)⁻¹ - 10)).re ≤ 0 := by
    rw [Complex.mul_re]
    simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (re_inv_cube_sub_ten_le_zero hz)
  have hexp : ‖Complex.exp ((n : ℂ) * (((1 - z) ^ 3)⁻¹ - 10))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_one_iff.mpr hre
  have hnorm : ‖fSeq n z‖ ≤ 1 / Real.sqrt Real.pi := by
    unfold fSeq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc
      1 / Real.sqrt Real.pi * ‖Complex.exp ((n : ℂ) * (((1 - z) ^ 3)⁻¹ - 10))‖
          ≤ 1 / Real.sqrt Real.pi * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 1 / Real.sqrt Real.pi := mul_one _
  have hsq : ‖fSeq n z‖ ^ 2 ≤ (1 / Real.sqrt Real.pi) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt Real.pi_pos)] at hsq
  exact hsq

private lemma volume_unitDisk : volume unitDisk = ENNReal.ofReal Real.pi := by
  simp only [unitDisk, Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul]
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]

private lemma volume_E0_lt_top : volume (unitDisk \ solidTriangle) < ⊤ := by
  calc
    volume (unitDisk \ solidTriangle) ≤ volume unitDisk := measure_mono Set.sdiff_subset
    _ = ENNReal.ofReal Real.pi := volume_unitDisk
    _ < ⊤ := ENNReal.ofReal_lt_top

private lemma fSeq_integrableOn (n : ℕ) :
    IntegrableOn (fun z => ‖fSeq n z‖ ^ 2) (unitDisk \ solidTriangle) volume := by
  have hcont : ContinuousOn (fun z => ‖fSeq n z‖ ^ 2) (unitDisk \ solidTriangle) :=
    ((fSeq_differentiableOn n).continuousOn.mono Set.sdiff_subset).norm.pow 2
  have hmeas : AEStronglyMeasurable (fun z => ‖fSeq n z‖ ^ 2)
      (volume.restrict (unitDisk \ solidTriangle)) :=
    hcont.aestronglyMeasurable isOpen_E0.measurableSet
  have hconst : IntegrableOn (fun _ : ℂ => (1 / Real.pi : ℝ)) (unitDisk \ solidTriangle) volume :=
    integrableOn_const volume_E0_lt_top.ne
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem isOpen_E0.measurableSet] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact fSeq_norm_sq_le n hz

private lemma fSeq_integral_le_one (n : ℕ) :
    ∫ z in (unitDisk \ solidTriangle), ‖fSeq n z‖ ^ 2 ≤ 1 := by
  have hconst : IntegrableOn (fun _ : ℂ => (1 / Real.pi : ℝ)) (unitDisk \ solidTriangle) volume :=
    integrableOn_const volume_E0_lt_top.ne
  calc
    ∫ z in (unitDisk \ solidTriangle), ‖fSeq n z‖ ^ 2
        ≤ ∫ _z in (unitDisk \ solidTriangle), (1 / Real.pi : ℝ) := by
      refine setIntegral_mono_on (fSeq_integrableOn n) hconst isOpen_E0.measurableSet ?_
      intro z hz
      exact fSeq_norm_sq_le n hz
    _ = (volume (unitDisk \ solidTriangle)).toReal * (1 / Real.pi) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real]
    _ ≤ (volume unitDisk).toReal * (1 / Real.pi) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact ENNReal.toReal_mono (by rw [volume_unitDisk]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.sdiff_subset)
    _ = Real.pi * (1 / Real.pi) := by
      rw [volume_unitDisk, ENNReal.toReal_ofReal (le_of_lt Real.pi_pos)]
    _ = 1 := by field_simp

private lemma fSeq_tendsto_atTop :
    Filter.Tendsto (fun n => ‖fSeq n (9 / 10 : ℂ)‖) Filter.atTop Filter.atTop := by
  have hval : ∀ n : ℕ, ‖fSeq n (9 / 10 : ℂ)‖ = (1 / Real.sqrt Real.pi) * Real.exp (990 * (n : ℝ)) := by
    intro n
    unfold fSeq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp]
    congr 1
    have hcalc : ((1 - (9 / 10 : ℂ)) ^ 3)⁻¹ - 10 = (990 : ℂ) := by norm_num
    rw [hcalc]
    have hre : ((n : ℂ) * (990 : ℂ)).re = 990 * (n : ℝ) := by
      rw [Complex.mul_re]
      simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      have h990 : (990 : ℂ).re = 990 := by norm_num
      rw [h990]; ring
    rw [hre]
  simp_rw [hval]
  have h1 : Filter.Tendsto (fun n : ℕ => (990 : ℝ) * (n : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun n : ℕ => Real.exp (990 * (n : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp h1
  exact Filter.Tendsto.const_mul_atTop (by positivity) h2

private lemma part1 :
    solidTriangle ⊆ Metric.closedBall (0 : ℂ) 1 ∧
      solidTriangle ∩ Metric.sphere (0 : ℂ) 1 = {1} ∧
      IsOpen (unitDisk \ solidTriangle) ∧
      ∃ (f : ℕ → ℂ → ℂ) (z₀ : ℂ),
        z₀ ∈ unitDisk \ (unitDisk \ solidTriangle) ∧
        (∀ n, DifferentiableOn ℂ (f n) unitDisk) ∧
        (∀ n, IntegrableOn (fun z => ‖f n z‖ ^ 2) (unitDisk \ solidTriangle) volume) ∧
        (∀ n, ∫ z in (unitDisk \ solidTriangle), ‖f n z‖ ^ 2 ≤ 1) ∧
        Filter.Tendsto (fun n => ‖f n z₀‖) Filter.atTop Filter.atTop := by
  refine ⟨solidTriangle_subset_closedBall, solidTriangle_inter_sphere, isOpen_E0,
    fSeq, (9 / 10 : ℂ), ?_, fSeq_differentiableOn, fSeq_integrableOn, fSeq_integral_le_one,
    fSeq_tendsto_atTop⟩
  refine ⟨?_, ?_⟩
  · simp only [unitDisk, Metric.mem_ball, dist_zero_right]
    norm_num
  · intro h
    apply h.2
    refine ⟨?_, ?_, ?_⟩
    · have : ((9 / 10 : ℂ)).re = 9 / 10 := by norm_num
      linarith
    · have : ((9 / 10 : ℂ)).re = 9 / 10 := by norm_num
      linarith
    · have hre : ((9 / 10 : ℂ)).re = 9 / 10 := by norm_num
      have him : ((9 / 10 : ℂ)).im = 0 := by norm_num
      rw [hre, him]
      norm_num

end Part1

section Part2

private lemma circleMap_eq_polarCoord_symm (ρ θ : ℝ) :
    circleMap (0 : ℂ) ρ θ = Complex.polarCoord.symm (ρ, θ) := by
  rw [circleMap, zero_add, Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin]

private lemma cauchy_circle_bound {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk)
    {r ρ : ℝ} (hr0 : 0 ≤ r) (hrρ : r < ρ) (hρ1 : ρ < 1)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.closedBall (0 : ℂ) r) :
    2 * Real.pi * (ρ - r) * ‖f z₀‖ ≤
      ρ * ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖f (Complex.polarCoord.symm (ρ, θ))‖ := by
  have hρ_pos : 0 < ρ := lt_of_le_of_lt hr0 hrρ
  have hz₀_norm : ‖z₀‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz₀
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) ρ := by
    simp only [Metric.mem_ball, dist_zero_right]
    linarith
  have hcl_sub : Metric.closedBall (0 : ℂ) ρ ⊆ unitDisk := by
    intro w hw
    simp only [Metric.mem_closedBall, dist_zero_right] at hw
    simp only [unitDisk, Metric.mem_ball, dist_zero_right]
    linarith
  have hdiff_cl : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) ρ) := by
    refine ⟨hf.mono (Metric.ball_subset_closedBall.trans hcl_sub), ?_⟩
    rw [closure_ball (0 : ℂ) (ne_of_gt hρ_pos)]
    exact hf.continuousOn.mono hcl_sub
  have hcauchy : (∮ z in C(0, ρ), (z - z₀)⁻¹ • f z) = (2 * Real.pi * Complex.I : ℂ) • f z₀ :=
    hdiff_cl.circleIntegral_sub_inv_smul hz₀_ball
  have hnorm_lhs : ‖(2 * Real.pi * Complex.I : ℂ) • f z₀‖ = 2 * Real.pi * ‖f z₀‖ := by
    rw [smul_eq_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
  have hnorm_le : 2 * Real.pi * ‖f z₀‖ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖deriv (circleMap (0 : ℂ) ρ) θ • ((circleMap (0 : ℂ) ρ θ - z₀)⁻¹ • f (circleMap (0 : ℂ) ρ θ))‖ := by
    rw [← hnorm_lhs, ← hcauchy, circleIntegral]
    exact intervalIntegral.norm_integral_le_integral_norm (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  have hcont_fcirc : Continuous (fun θ : ℝ => ‖f (circleMap (0 : ℂ) ρ θ)‖) := by
    have hcirc_cont : Continuous (circleMap (0 : ℂ) ρ) := continuous_circleMap 0 ρ
    have hmaps : Set.MapsTo (circleMap (0 : ℂ) ρ) Set.univ unitDisk := by
      intro θ _
      simp only [unitDisk, Metric.mem_ball, dist_zero_right, circleMap, zero_add, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos), Complex.norm_exp_ofReal_mul_I,
        mul_one]
      exact hρ1
    exact (continuousOn_univ.mp (hf.continuousOn.comp hcirc_cont.continuousOn hmaps)).norm
  have hcont_integrand : Continuous (fun θ : ℝ =>
      ‖deriv (circleMap (0 : ℂ) ρ) θ •
        ((circleMap (0 : ℂ) ρ θ - z₀)⁻¹ • f (circleMap (0 : ℂ) ρ θ))‖) := by
    have hsub_ne : ∀ θ : ℝ, circleMap (0 : ℂ) ρ θ - z₀ ≠ 0 := by
      intro θ h0
      have heq : circleMap (0 : ℂ) ρ θ = z₀ := sub_eq_zero.mp h0
      have h1 : ‖circleMap (0 : ℂ) ρ θ‖ = ρ := by
        simp [circleMap, Real.norm_of_nonneg (le_of_lt hρ_pos)]
      rw [heq] at h1
      linarith
    have hcirc_cont : Continuous (circleMap (0 : ℂ) ρ) := continuous_circleMap 0 ρ
    have hderiv_cont : Continuous (fun θ : ℝ => deriv (circleMap (0 : ℂ) ρ) θ) := by
      simp_rw [deriv_circleMap]
      exact hcirc_cont.mul continuous_const
    have hf_cont : Continuous (fun θ : ℝ => f (circleMap (0 : ℂ) ρ θ)) := by
      have hmaps : Set.MapsTo (circleMap (0 : ℂ) ρ) Set.univ unitDisk := by
        intro θ _
        simp only [unitDisk, Metric.mem_ball, dist_zero_right, circleMap, zero_add, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos), Complex.norm_exp_ofReal_mul_I,
          mul_one]
        exact hρ1
      exact continuousOn_univ.mp (hf.continuousOn.comp hcirc_cont.continuousOn hmaps)
    exact (hderiv_cont.smul (((hcirc_cont.sub continuous_const).inv₀ hsub_ne).smul hf_cont)).norm
  have hpt : ∀ θ : ℝ,
      ‖deriv (circleMap (0 : ℂ) ρ) θ •
        ((circleMap (0 : ℂ) ρ θ - z₀)⁻¹ • f (circleMap (0 : ℂ) ρ θ))‖ ≤
        (ρ / (ρ - r)) * ‖f (circleMap (0 : ℂ) ρ θ)‖ := by
    intro θ
    rw [deriv_circleMap, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_I, mul_one, norm_inv]
    have hcnorm : ‖circleMap (0 : ℂ) ρ θ‖ = ρ := by
      simp [circleMap, Real.norm_of_nonneg (le_of_lt hρ_pos)]
    rw [hcnorm]
    have hdist : ρ - r ≤ ‖circleMap (0 : ℂ) ρ θ - z₀‖ := by
      have h1 : ‖circleMap (0 : ℂ) ρ θ‖ - ‖z₀‖ ≤ ‖circleMap (0 : ℂ) ρ θ - z₀‖ :=
        norm_sub_norm_le _ _
      linarith
    have hinv : ‖circleMap (0 : ℂ) ρ θ - z₀‖⁻¹ ≤ (ρ - r)⁻¹ :=
      inv_anti₀ (by linarith) hdist
    calc
      ρ * (‖circleMap (0 : ℂ) ρ θ - z₀‖⁻¹ * ‖f (circleMap (0 : ℂ) ρ θ)‖)
          ≤ ρ * ((ρ - r)⁻¹ * ‖f (circleMap (0 : ℂ) ρ θ)‖) := by
        gcongr
      _ = (ρ / (ρ - r)) * ‖f (circleMap (0 : ℂ) ρ θ)‖ := by ring
  have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖deriv (circleMap (0 : ℂ) ρ) θ •
        ((circleMap (0 : ℂ) ρ θ - z₀)⁻¹ • f (circleMap (0 : ℂ) ρ θ))‖ ≤
      (ρ / (ρ - r)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap (0 : ℂ) ρ θ)‖ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by positivity)
      (hcont_integrand.intervalIntegrable _ _)
      ((continuous_const.mul hcont_fcirc).intervalIntegrable _ _)
      (fun θ _ => hpt θ)
  have hper : Function.Periodic (fun θ : ℝ => ‖f (circleMap (0 : ℂ) ρ θ)‖) (2 * Real.pi) := by
    intro θ
    simp only [circleMap, zero_add]
    congr 2
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap (0 : ℂ) ρ θ)‖ =
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖f (Complex.polarCoord.symm (ρ, θ))‖ := by
    have h1 := hper.intervalIntegral_add_eq 0 (-Real.pi)
    rw [zero_add, show (-Real.pi : ℝ) + 2 * Real.pi = Real.pi by ring] at h1
    rw [h1, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    congr 1
    ext θ
    rw [circleMap_eq_polarCoord_symm]
  have hcomb : 2 * Real.pi * ‖f z₀‖ ≤
      (ρ / (ρ - r)) * ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖f (Complex.polarCoord.symm (ρ, θ))‖ := by
    rw [← hshift]
    exact hnorm_le.trans hint_le
  have hmul := mul_le_mul_of_nonneg_left hcomb (by linarith : 0 ≤ ρ - r)
  have hcancel : (ρ - r) * ((ρ / (ρ - r)) *
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖f (Complex.polarCoord.symm (ρ, θ))‖) =
      ρ * ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖f (Complex.polarCoord.symm (ρ, θ))‖ := by
    have hne : ρ - r ≠ 0 := by linarith
    field_simp
  linarith

private lemma cauchy_schwarz_polar {Q : Set (ℝ × ℝ)} {h : ℝ × ℝ → ℝ}
    (hQ_meas : MeasurableSet Q)
    (hp_pos : ∀ p ∈ Q, 0 ≤ p.1)
    (hh_nonneg : ∀ p ∈ Q, 0 ≤ h p)
    (hint1 : IntegrableOn (fun p => p.1 * h p) Q volume)
    (hint2 : IntegrableOn (fun p => p.1 * h p ^ 2) Q volume)
    (hintM : IntegrableOn (fun p : ℝ × ℝ => p.1) Q volume)
    (hM_pos : 0 < ∫ p in Q, p.1) :
    (∫ p in Q, p.1 * h p) ^ 2 ≤ (∫ p in Q, p.1) * (∫ p in Q, p.1 * h p ^ 2) := by
  set I₁ : ℝ := ∫ p in Q, p.1 * h p
  set I₂ : ℝ := ∫ p in Q, p.1 * h p ^ 2
  set M : ℝ := ∫ p in Q, p.1
  have hI₁_nonneg : 0 ≤ I₁ :=
    setIntegral_nonneg hQ_meas (fun p hp => mul_nonneg (hp_pos p hp) (hh_nonneg p hp))
  have hI₂_nonneg : 0 ≤ I₂ :=
    setIntegral_nonneg hQ_meas (fun p hp => mul_nonneg (hp_pos p hp) (sq_nonneg _))
  have hquad : ∀ c : ℝ, 0 ≤ c ^ 2 * I₂ - 2 * c * I₁ + M := by
    intro c
    have hnonneg : 0 ≤ ∫ p in Q, p.1 * (c * h p - 1) ^ 2 :=
      setIntegral_nonneg hQ_meas (fun p hp => mul_nonneg (hp_pos p hp) (sq_nonneg _))
    have hexpand : ∫ p in Q, p.1 * (c * h p - 1) ^ 2 = c ^ 2 * I₂ - 2 * c * I₁ + M := by
      have hfun : (fun p : ℝ × ℝ => p.1 * (c * h p - 1) ^ 2) =
          (fun p => (c ^ 2 * (p.1 * h p ^ 2) - 2 * c * (p.1 * h p)) + p.1) := by
        ext p; ring
      have hsub_int : IntegrableOn
          (fun p : ℝ × ℝ => c ^ 2 * (p.1 * h p ^ 2) - 2 * c * (p.1 * h p)) Q volume :=
        (hint2.const_mul (c ^ 2)).sub (hint1.const_mul (2 * c))
      rw [hfun, integral_add hsub_int hintM,
        integral_sub (hint2.const_mul (c ^ 2)) (hint1.const_mul (2 * c)),
        integral_const_mul, integral_const_mul]
    linarith
  rcases eq_or_lt_of_le hI₂_nonneg with hI₂_eq | hI₂_pos
  · have hI₁_eq : I₁ = 0 := by
      by_contra hne
      have hI₁_pos : 0 < I₁ := lt_of_le_of_ne hI₁_nonneg (Ne.symm hne)
      have h := hquad (M / I₁)
      rw [← hI₂_eq, mul_zero, zero_sub] at h
      have hsimpl : 2 * (M / I₁) * I₁ = 2 * M := by field_simp
      linarith
    rw [hI₁_eq, ← hI₂_eq]
    norm_num
  · have h := hquad (I₁ / I₂)
    have hsimpl : (I₁ / I₂) ^ 2 * I₂ - 2 * (I₁ / I₂) * I₁ + M = M - I₁ ^ 2 / I₂ := by
      field_simp
      ring
    rw [hsimpl] at h
    have hdiv : I₁ ^ 2 / I₂ ≤ M := by linarith
    have hmul := (div_le_iff₀ hI₂_pos).mp hdiv
    linarith

private lemma part2 :
    ∀ (E : Set ℂ), IsOpen E → E ⊆ unitDisk →
      (∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ unitDisk \ Metric.closedBall (0 : ℂ) (1 - ε) ⊆ E) →
      ∀ r : ℝ, 0 ≤ r → r < 1 →
        ∃ C : ℝ, 0 < C ∧
          ∀ f : ℂ → ℂ, DifferentiableOn ℂ f unitDisk →
            IntegrableOn (fun z => ‖f z‖ ^ 2) E volume →
            ∀ z₀ ∈ Metric.closedBall (0 : ℂ) r,
              ‖f z₀‖ ^ 2 ≤ C * ∫ z in E, ‖f z‖ ^ 2 := by
  intro E _ _ hε r hr0 hr1
  rcases hε with ⟨ε, hε0, hε1, hE_ann⟩
  set m : ℝ := max r (1 - ε)
  have hm_lt1 : m < 1 := max_lt hr1 (by linarith)
  have hm_pos : 0 < m := lt_of_lt_of_le (by linarith : 0 < 1 - ε) (le_max_right _ _)
  set r₁ : ℝ := m + (1 - m) / 3
  set r₂ : ℝ := m + 2 * (1 - m) / 3
  have hm_lt_r₁ : m < r₁ := by dsimp only [r₁]; linarith
  have hr_lt_r₁ : r < r₁ := lt_of_le_of_lt (le_max_left r (1 - ε)) hm_lt_r₁
  have h1mε_lt_r₁ : 1 - ε < r₁ := lt_of_le_of_lt (le_max_right r (1 - ε)) hm_lt_r₁
  have hr₁_pos : 0 < r₁ := lt_of_le_of_lt hr0 hr_lt_r₁
  have hr₁_lt_r₂ : r₁ < r₂ := by dsimp only [r₁, r₂]; linarith
  have hr₂_lt_1 : r₂ < 1 := by dsimp only [r₂]; linarith
  set Q : Set (ℝ × ℝ) := Set.Ioo r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hQ_meas : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_Ioo
  set M : ℝ := ∫ p in Q, p.1
  have hM_val : M = Real.pi * (r₂ ^ 2 - r₁ ^ 2) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ => p.1) (Set.Icc r₁ r₂ ×ˢ Set.Icc (-Real.pi) Real.pi) :=
      continuous_fst.continuousOn
    have hintM : IntegrableOn (fun p : ℝ × ℝ => p.1) Q volume :=
      (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    rw [show M = ∫ p in Q, p.1 from rfl, Measure.volume_eq_prod,
      MeasureTheory.setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using hintM)]
    simp_rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi)]
    rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (le_of_lt hr₁_lt_r₂), integral_id]
    ring
  have hM_pos : 0 < M := by
    rw [hM_val]
    have hdiff : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
    exact mul_pos Real.pi_pos hdiff
  set K : ℝ := 2 * Real.pi * (r₁ - r) * (r₂ - r₁)
  have hK_pos : 0 < K := by
    have h1 : 0 < r₁ - r := by linarith
    have h2 : 0 < r₂ - r₁ := by linarith
    positivity
  refine ⟨M / K ^ 2, div_pos hM_pos (sq_pos_of_pos hK_pos), ?_⟩
  intro f hf hf_int z₀ hz₀
  set A : Set ℂ := {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hA_sub_E : A ⊆ E := by
    intro w hw
    apply hE_ann
    refine ⟨?_, ?_⟩
    · simp only [unitDisk, Metric.mem_ball, dist_zero_right]
      linarith [hw.2]
    · simp only [Metric.mem_closedBall, dist_zero_right, not_le]
      linarith [hw.1]
  have hpolar_maps : Set.MapsTo Complex.polarCoord.symm
      (Set.Icc r₁ r₂ ×ˢ Set.Icc (-Real.pi) Real.pi) unitDisk := by
    intro p hp
    simp only [unitDisk, Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm]
    rw [abs_of_pos (lt_of_lt_of_le hr₁_pos hp.1.1)]
    exact lt_of_le_of_lt hp.1.2 hr₂_lt_1
  have hpolar_cont : ContinuousOn (fun p : ℝ × ℝ => ‖f (Complex.polarCoord.symm p)‖)
      (Set.Icc r₁ r₂ ×ˢ Set.Icc (-Real.pi) Real.pi) := by
    have hsymm_cont : Continuous Complex.polarCoord.symm := by
      have : Complex.polarCoord.symm =
          fun p : ℝ × ℝ => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) := by
        ext p; exact Complex.polarCoord_symm_apply p
      rw [this]
      fun_prop
    exact (hf.continuousOn.comp hsymm_cont.continuousOn hpolar_maps).norm
  have hcomp_Q : IsCompact (Set.Icc r₁ r₂ ×ˢ Set.Icc (-Real.pi) Real.pi) :=
    isCompact_Icc.prod isCompact_Icc
  have hQ_sub_cc : Q ⊆ Set.Icc r₁ r₂ ×ˢ Set.Icc (-Real.pi) Real.pi :=
    Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  have hint1 : IntegrableOn (fun p : ℝ × ℝ => p.1 * ‖f (Complex.polarCoord.symm p)‖) Q volume :=
    ((continuous_fst.continuousOn.mul hpolar_cont).integrableOn_compact hcomp_Q).mono_set hQ_sub_cc
  have hint2 : IntegrableOn (fun p : ℝ × ℝ => p.1 * ‖f (Complex.polarCoord.symm p)‖ ^ 2) Q volume :=
    ((continuous_fst.continuousOn.mul (hpolar_cont.pow 2)).integrableOn_compact hcomp_Q).mono_set
      hQ_sub_cc
  have hintM : IntegrableOn (fun p : ℝ × ℝ => p.1) Q volume :=
    (continuous_fst.continuousOn.integrableOn_compact hcomp_Q).mono_set hQ_sub_cc
  have hCS : (∫ p in Q, p.1 * ‖f (Complex.polarCoord.symm p)‖) ^ 2 ≤
      M * (∫ p in Q, p.1 * ‖f (Complex.polarCoord.symm p)‖ ^ 2) :=
    cauchy_schwarz_polar hQ_meas (fun p hp => le_of_lt (hr₁_pos.trans hp.1.1))
      (fun p _ => norm_nonneg _) hint1 hint2 hintM hM_pos
  have hI₁_lb : K * ‖f z₀‖ ≤ ∫ p in Q, p.1 * ‖f (Complex.polarCoord.symm p)‖ := by
    rw [Measure.volume_eq_prod,
      MeasureTheory.setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using hint1)]
    have hinner_int : IntegrableOn
        (fun ρ : ℝ => ∫ θ in Set.Ioo (-Real.pi) Real.pi, ρ * ‖f (Complex.polarCoord.symm (ρ, θ))‖)
        (Set.Ioo r₁ r₂) volume := by
      have hint1_prod : Integrable (fun p : ℝ × ℝ => p.1 * ‖f (Complex.polarCoord.symm p)‖)
          ((volume.restrict (Set.Ioo r₁ r₂)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact hint1
      have h := (MeasureTheory.integrable_prod_iff hint1_prod.aestronglyMeasurable).mp hint1_prod
      have hcont_outer : IntegrableOn
          (fun ρ : ℝ => ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖ρ * ‖f (Complex.polarCoord.symm (ρ, θ))‖‖)
          (Set.Ioo r₁ r₂) volume := h.2
      refine hcont_outer.congr_fun ?_ measurableSet_Ioo
      intro ρ hρ
      apply setIntegral_congr_fun measurableSet_Ioo
      intro θ _
      exact Real.norm_of_nonneg (mul_nonneg (le_of_lt (hr₁_pos.trans hρ.1)) (norm_nonneg _))
    have hconst_int : IntegrableOn (fun _ : ℝ => 2 * Real.pi * (r₁ - r) * ‖f z₀‖)
        (Set.Ioo r₁ r₂) volume :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hK_eq : K * ‖f z₀‖ =
        ∫ _ρ in Set.Ioo r₁ r₂, 2 * Real.pi * (r₁ - r) * ‖f z₀‖ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ r₂ - r₁)]
      dsimp only [K]
      ring
    rw [hK_eq]
    refine setIntegral_mono_on hconst_int hinner_int measurableSet_Ioo ?_
    intro ρ hρ
    rw [integral_const_mul]
    have hc := cauchy_circle_bound hf hr0 (hr_lt_r₁.trans hρ.1) (hρ.2.trans hr₂_lt_1) hz₀
    have hmono : 2 * Real.pi * (r₁ - r) * ‖f z₀‖ ≤ 2 * Real.pi * (ρ - r) * ‖f z₀‖ := by
      have h1 : 0 ≤ 2 * Real.pi * ‖f z₀‖ := by positivity
      nlinarith [hρ.1]
    exact hmono.trans hc
  have hI₂_eq : ∫ p in Q, p.1 * ‖f (Complex.polarCoord.symm p)‖ ^ 2 = ∫ z in A, ‖f z‖ ^ 2 := by
    have hpol := Complex.integral_comp_polarCoord_symm (A.indicator (fun z => ‖f z‖ ^ 2))
    rw [integral_indicator hA_open.measurableSet] at hpol
    rw [← hpol]
    have hind : ∫ p in polarCoord.target,
        p.1 • A.indicator (fun z => ‖f z‖ ^ 2) (Complex.polarCoord.symm p) =
        ∫ p in polarCoord.target,
          Q.indicator (fun p : ℝ × ℝ => p.1 * ‖f (Complex.polarCoord.symm p)‖ ^ 2) p := by
      refine setIntegral_congr_fun (by rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo) ?_
      intro p hp
      rw [polarCoord_target] at hp
      have hp1_pos : 0 < p.1 := hp.1
      have hmem_iff : Complex.polarCoord.symm p ∈ A ↔ p ∈ Q := by
        change (r₁ < ‖Complex.polarCoord.symm p‖ ∧ ‖Complex.polarCoord.symm p‖ < r₂) ↔
          p.1 ∈ Set.Ioo r₁ r₂ ∧ p.2 ∈ Set.Ioo (-Real.pi) Real.pi
        rw [Complex.norm_polarCoord_symm, abs_of_pos hp1_pos]
        exact ⟨fun h => ⟨h, hp.2⟩, fun h => h.1⟩
      dsimp only
      by_cases hpQ : p ∈ Q
      · have hpA : Complex.polarCoord.symm p ∈ A := hmem_iff.mpr hpQ
        rw [Set.indicator_of_mem hpA, Set.indicator_of_mem hpQ, smul_eq_mul]
      · have hpA : Complex.polarCoord.symm p ∉ A := mt hmem_iff.mp hpQ
        rw [Set.indicator_of_notMem hpA, Set.indicator_of_notMem hpQ, smul_zero]
    rw [hind, setIntegral_indicator hQ_meas]
    have hinter : polarCoord.target ∩ Q = Q := by
      rw [Set.inter_eq_right, polarCoord_target]
      exact Set.prod_mono (fun ρ hρ => hr₁_pos.trans hρ.1) Set.Subset.rfl
    rw [hinter]
  have hI₂_le : ∫ p in Q, p.1 * ‖f (Complex.polarCoord.symm p)‖ ^ 2 ≤ ∫ z in E, ‖f z‖ ^ 2 := by
    rw [hI₂_eq]
    exact setIntegral_mono_set hf_int
      (Filter.Eventually.of_forall fun z => sq_nonneg _)
      (Filter.Eventually.of_forall hA_sub_E)
  have hsq_lb : K ^ 2 * ‖f z₀‖ ^ 2 ≤ (∫ p in Q, p.1 * ‖f (Complex.polarCoord.symm p)‖) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hI₁_lb 2
    rw [mul_pow] at h1
    exact h1
  have htot : K ^ 2 * ‖f z₀‖ ^ 2 ≤ M * ∫ z in E, ‖f z‖ ^ 2 := by
    calc
      K ^ 2 * ‖f z₀‖ ^ 2 ≤ (∫ p in Q, p.1 * ‖f (Complex.polarCoord.symm p)‖) ^ 2 := hsq_lb
      _ ≤ M * ∫ p in Q, p.1 * ‖f (Complex.polarCoord.symm p)‖ ^ 2 := hCS
      _ ≤ M * ∫ z in E, ‖f z‖ ^ 2 := mul_le_mul_of_nonneg_left hI₂_le (le_of_lt hM_pos)
  have hdiv := (le_div_iff₀ (sq_pos_of_pos hK_pos)).mpr (by linarith : ‖f z₀‖ ^ 2 * K ^ 2 ≤ M * ∫ z in E, ‖f z‖ ^ 2)
  calc
    ‖f z₀‖ ^ 2 ≤ M * (∫ z in E, ‖f z‖ ^ 2) / K ^ 2 := hdiv
    _ = M / K ^ 2 * ∫ z in E, ‖f z‖ ^ 2 := by ring

end Part2

end OMA.P_mo_232000

theorem OMA.solution : type_of% @OMA.S_mo_232000.main :=
  ⟨OMA.P_mo_232000.part1, OMA.P_mo_232000.part2⟩
