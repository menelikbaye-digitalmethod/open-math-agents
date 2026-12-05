import OMAStatements.S_mo_234848

open MeasureTheory

namespace OMA.Mo234848

noncomputable section

private def eta (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma eta_pos (n : ℕ) : 0 < eta n := by
  dsimp only [eta]
  positivity

private lemma eta_tendsto : Filter.Tendsto eta Filter.atTop (nhds 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private def f (n : ℕ) (z : ℂ) : ℂ :=
  ((Real.sqrt (eta n) : ℝ) : ℂ) /
    (z + ((2 * eta n : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I)

private def u (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  ‖f n ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖

private lemma denom_re (n : ℕ) (z : ℂ) :
    (z + ((2 * eta n : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I).re = z.re + 2 * eta n := by
  simp

private lemma denom_im (n : ℕ) (z : ℂ) :
    (z + ((2 * eta n : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I).im = z.im - 1 / 2 := by
  simp

private lemma denom_ne_zero (n : ℕ) {z : ℂ} (hz : -eta n ≤ z.re) :
    z + ((2 * eta n : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  rw [denom_re, Complex.zero_re] at hre
  have hpos := eta_pos n
  linarith

private lemma f_differentiableAt (n : ℕ) {z : ℂ} (hz : -eta n ≤ z.re) :
    DifferentiableAt ℂ (f n) z := by
  unfold f
  refine DifferentiableAt.div (differentiableAt_const _) ?_ (denom_ne_zero n hz)
  exact (differentiableAt_id.add (differentiableAt_const _)).sub (differentiableAt_const _)

private lemma f_continuousOn_half (n : ℕ) :
    ContinuousOn (f n) {z : ℂ | -eta n ≤ z.re} :=
  fun _ hz => (f_differentiableAt n hz).continuousAt.continuousWithinAt

private lemma u_continuousOn_half (n : ℕ) :
    ContinuousOn (u n) {p : ℝ × ℝ | -eta n ≤ p.1} := by
  have hmap : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hsub : Set.MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
      {p : ℝ × ℝ | -eta n ≤ p.1} {z : ℂ | -eta n ≤ z.re} := by
    intro p hp
    simpa using hp
  exact continuous_norm.comp_continuousOn ((f_continuousOn_half n).comp hmap.continuousOn hsub)

private lemma u_sq_eq (n : ℕ) (p : ℝ × ℝ) :
    u n p ^ 2 = eta n / ((p.1 + 2 * eta n) ^ 2 + (p.2 - 1 / 2) ^ 2) := by
  dsimp only [u, f]
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (eta_pos n).le]
  congr 1
  rw [Complex.sq_norm, Complex.normSq_apply, denom_re, denom_im]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  ring

private lemma circleMap_coords (x y r θ : ℝ) :
    circleMap ((x : ℂ) + (y : ℂ) * Complex.I) r θ =
      ((x + r * Real.cos θ : ℝ) : ℂ) + ((y + r * Real.sin θ : ℝ) : ℂ) * Complex.I := by
  rw [circleMap]
  apply Complex.ext
  · simp [Complex.exp_mul_I]
  · simp [Complex.exp_mul_I]

private lemma u_subharmonicOn (n : ℕ) :
    OMA.S_mo_234848.SubharmonicOn (u n) (OMA.S_mo_234848.G (eta n)) := by
  refine ⟨?_, ?_⟩
  · have hsub : OMA.S_mo_234848.G (eta n) ⊆ {p : ℝ × ℝ | -eta n ≤ p.1} := by
      intro p hp
      exact le_of_lt hp.1.1
    exact ((u_continuousOn_half n).mono hsub).upperSemicontinuousOn
  · intro x y r hr hdisc
    set c : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have hcb : ∀ z ∈ Metric.closedBall c r, -eta n ≤ z.re := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hsq : ‖z - c‖ ^ 2 ≤ r ^ 2 := by
        nlinarith [norm_nonneg (z - c)]
      have hre_im : (z.re - x) ^ 2 + (z.im - y) ^ 2 ≤ r ^ 2 := by
        have hnorm : ‖z - c‖ ^ 2 = (z.re - x) ^ 2 + (z.im - y) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [c, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
            Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add]
          ring
        linarith
      exact le_of_lt (hdisc z.re z.im hre_im).1.1
    have hdiff : DiffContOnCl ℂ (f n) (Metric.ball c r) := by
      refine ⟨fun z hz => (f_differentiableAt n (hcb z (Metric.ball_subset_closedBall hz))).differentiableWithinAt,
        ?_⟩
      exact (f_continuousOn_half n).mono fun z hz =>
        hcb z (Metric.closure_ball_subset_closedBall hz)
    have hcauchy := hdiff.circleIntegral_sub_inv_smul (Metric.mem_ball_self hr)
    have hcirc :
        ∮ z in C(c, r), (z - c)⁻¹ • f n z =
          Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), f n (circleMap c r θ) := by
      rw [circleIntegral, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [deriv_circleMap, circleMap_sub_center, smul_eq_mul, smul_eq_mul]
      have hne : circleMap 0 r θ ≠ 0 := by
        rw [circleMap, zero_add]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
      field_simp [hne]
    rw [hcirc, smul_eq_mul] at hcauchy
    have hmean :
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f n (circleMap c r θ) =
          (2 * (Real.pi : ℂ)) * f n c := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      rw [hcauchy]
      ring
    have hnorm_le :=
      intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 2 * Real.pi)
        (f := fun θ => f n (circleMap c r θ)) (μ := volume) Real.two_pi_pos.le
    rw [hmean, norm_mul, show ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]]
      at hnorm_le
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    have hfinal : ‖f n c‖ ≤
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f n (circleMap c r θ)‖ := by
      have hmul := mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr h2pi_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ h2pi_pos.ne', one_mul] at hmul
    have hint_eq :
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f n (circleMap c r θ)‖ =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), u n (x + r * Real.cos θ, y + r * Real.sin θ) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      dsimp only [u, c]
      rw [circleMap_coords]
    simpa only [u, c, hint_eq] using hfinal

private lemma u_sq_integrableOn (n : ℕ) :
    IntegrableOn (fun p => u n p ^ 2) (OMA.S_mo_234848.G (eta n)) := by
  set K : Set (ℝ × ℝ) := Set.Icc (-eta n) (eta n) ×ˢ Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ {p : ℝ × ℝ | -eta n ≤ p.1} := fun p hp => hp.1.1
  have hcont : ContinuousOn (fun p => u n p ^ 2) K :=
    ((u_continuousOn_half n).mono hK_sub).pow 2
  have hG_sub : OMA.S_mo_234848.G (eta n) ⊆ K :=
    Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  exact (hcont.integrableOn_compact hK_compact).mono_set hG_sub

private lemma y_integral_bound (n : ℕ) :
    ∫ y in Set.Ioo (0 : ℝ) 1, eta n / (eta n ^ 2 + (y - 1 / 2) ^ 2) ≤ Real.pi := by
  have he : 0 < eta n := eta_pos n
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  let F : ℝ → ℝ := fun y => Real.arctan ((y - 1 / 2) / eta n)
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (eta n / (eta n ^ 2 + (y - 1 / 2) ^ 2)) y := by
    intro y _
    have hinner : HasDerivAt (fun t : ℝ => (t - 1 / 2) / eta n) (1 / eta n) y := by
      simpa using ((hasDerivAt_id y).sub_const (1 / 2 : ℝ)).div_const (eta n)
    have hcomp := (Real.hasDerivAt_arctan ((y - 1 / 2) / eta n)).comp y hinner
    refine hcomp.congr_deriv ?_
    have hne1 : eta n ^ 2 + (y - 1 / 2) ^ 2 ≠ 0 := by positivity
    have hne2 : 1 + ((y - 1 / 2) / eta n) ^ 2 ≠ 0 := by positivity
    have hden : (1 + ((y - 1 / 2) / eta n) ^ 2) * eta n ^ 2 = eta n ^ 2 + (y - 1 / 2) ^ 2 := by
      rw [add_mul, one_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 he.ne')]
    rw [eq_div_iff hne1, ← hden]
    have hinv : (1 / (1 + ((y - 1 / 2) / eta n) ^ 2)) * (1 + ((y - 1 / 2) / eta n) ^ 2) = 1 :=
      one_div_mul_cancel hne2
    calc
      1 / (1 + ((y - 1 / 2) / eta n) ^ 2) * (1 / eta n) *
          ((1 + ((y - 1 / 2) / eta n) ^ 2) * eta n ^ 2)
          = (1 / (1 + ((y - 1 / 2) / eta n) ^ 2) * (1 + ((y - 1 / 2) / eta n) ^ 2)) *
              (eta n ^ 2 / eta n) := by ring
      _ = 1 * (eta n * eta n / eta n) := by rw [hinv, sq]
      _ = eta n := by rw [one_mul, mul_div_cancel_right₀ _ he.ne']
  have hint : IntervalIntegrable (fun y : ℝ => eta n / (eta n ^ 2 + (y - 1 / 2) ^ 2)) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    refine continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2)) ?_
    intro y
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 := Real.arctan_lt_pi_div_two ((1 - 1 / 2) / eta n)
  have h2 := Real.neg_pi_div_two_lt_arctan ((0 - 1 / 2) / eta n)
  dsimp only [F]
  linarith

private lemma u_sq_integral_bound (n : ℕ) :
    ∫ p in OMA.S_mo_234848.G (eta n), u n p ^ 2 ≤ (2 * Real.pi) * eta n := by
  have he : 0 < eta n := eta_pos n
  let g : ℝ → ℝ := fun y => eta n / (eta n ^ 2 + (y - 1 / 2) ^ 2)
  have hg_cont : Continuous g := by
    refine continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2)) ?_
    intro y
    positivity
  have hg_int : IntegrableOn (fun p : ℝ × ℝ => (1 : ℝ) * g p.2) (OMA.S_mo_234848.G (eta n)) := by
    set K : Set (ℝ × ℝ) := Set.Icc (-eta n) (eta n) ×ˢ Set.Icc (0 : ℝ) 1
    have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hcont : Continuous (fun p : ℝ × ℝ => (1 : ℝ) * g p.2) :=
      continuous_const.mul (hg_cont.comp continuous_snd)
    have hG_sub : OMA.S_mo_234848.G (eta n) ⊆ K :=
      Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
    exact (hcont.continuousOn.integrableOn_compact hK_compact).mono_set hG_sub
  have hmono :
      ∫ p in OMA.S_mo_234848.G (eta n), u n p ^ 2 ≤
        ∫ p in OMA.S_mo_234848.G (eta n), (1 : ℝ) * g p.2 := by
    refine MeasureTheory.setIntegral_mono_on (u_sq_integrableOn n) hg_int
      (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
    rw [u_sq_eq, one_mul]
    have hx : eta n < p.1 + 2 * eta n := by
      have := hp.1.1
      linarith
    have hden_le : eta n ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ (p.1 + 2 * eta n) ^ 2 + (p.2 - 1 / 2) ^ 2 := by
      nlinarith
    exact div_le_div_of_nonneg_left he.le (by positivity) hden_le
  have hprod :
      ∫ p in OMA.S_mo_234848.G (eta n), (1 : ℝ) * g p.2 =
        (∫ _ in Set.Ioo (-eta n) (eta n), (1 : ℝ)) * (∫ y in Set.Ioo (0 : ℝ) 1, g y) := by
    change ∫ p in Set.Ioo (-eta n) (eta n) ×ˢ Set.Ioo (0 : ℝ) 1, (1 : ℝ) * g p.2 ∂(volume.prod volume) = _
    exact MeasureTheory.setIntegral_prod_mul (fun _ => (1 : ℝ)) g
      (Set.Ioo (-eta n) (eta n)) (Set.Ioo (0 : ℝ) 1)
  have hx_int : ∫ _ in Set.Ioo (-eta n) (eta n), (1 : ℝ) = 2 * eta n := by
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -eta n ≤ eta n),
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  calc
    ∫ p in OMA.S_mo_234848.G (eta n), u n p ^ 2
        ≤ ∫ p in OMA.S_mo_234848.G (eta n), (1 : ℝ) * g p.2 := hmono
    _ = (2 * eta n) * (∫ y in Set.Ioo (0 : ℝ) 1, g y) := by rw [hprod, hx_int]
    _ ≤ (2 * eta n) * Real.pi :=
        mul_le_mul_of_nonneg_left (y_integral_bound n) (by positivity)
    _ = (2 * Real.pi) * eta n := by ring

private lemma u_at_zero_half (n : ℕ) : u n (0, 1 / 2) = Real.sqrt ((n : ℝ) + 1) / 2 := by
  have hsq : u n (0, 1 / 2) ^ 2 = (Real.sqrt ((n : ℝ) + 1) / 2) ^ 2 := by
    rw [u_sq_eq]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_pow, Real.sq_sqrt hpos.le]
    dsimp only [eta]
    field_simp [hpos.ne']
    ring
  have h1 : 0 ≤ u n (0, 1 / 2) := norm_nonneg _
  have h2 : 0 ≤ Real.sqrt ((n : ℝ) + 1) / 2 := by positivity
  nlinarith [sq_nonneg (u n (0, 1 / 2) - Real.sqrt ((n : ℝ) + 1) / 2)]

end

end OMA.Mo234848

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234848.main) := by
  intro hmain
  rcases hmain OMA.Mo234848.eta OMA.Mo234848.u (2 * Real.pi)
    OMA.Mo234848.eta_pos
    OMA.Mo234848.eta_tendsto
    OMA.Mo234848.u_subharmonicOn
    (fun n p _ => norm_nonneg _)
    OMA.Mo234848.u_sq_integrableOn
    OMA.Mo234848.u_sq_integral_bound with ⟨M, hM⟩
  set B : ℝ := 2 * max M 0 + 1
  set n : ℕ := Nat.ceil (B ^ 2)
  have hB_pos : 0 < B := by
    dsimp only [B]
    linarith [le_max_right M 0]
  have hn : B ^ 2 < (n : ℝ) + 1 := by
    have hle : B ^ 2 ≤ (n : ℝ) := Nat.le_ceil (B ^ 2)
    linarith
  have hsqrt : B < Real.sqrt ((n : ℝ) + 1) := by
    rw [← Real.sqrt_sq hB_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg B) hn
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) := by
    constructor <;> norm_num
  have hle := hM n (1 / 2) hhalf_mem
  rw [OMA.Mo234848.u_at_zero_half] at hle
  have hM_le : M ≤ max M 0 := le_max_left M 0
  dsimp only [B] at hsqrt
  linarith
