import OMAStatements.S_arxiv_2109_11006

/-!
The sharp Erdős–Turán inequality follows by testing the radial difference of the logarithmic
potential against a semicircle majorant of each arc. The Amoroso–Mignotte construction,
with a prescribed root multiplicity and a small coefficient norm, gives sharpness.
-/

open Set Metric MeasureTheory Filter Polynomial
open scoped Real BigOperators Topology

namespace OMA.S_arxiv_2109_11006

private noncomputable abbrev period : ℝ := 2 * π

private theorem period_pos : 0 < period := by positivity

private theorem discrepancy_bdd (f : ℂ[X]) (hf : 0 < f.natDegree) :
    BddAbove {s : ℝ | ∃ a b : ℝ, a ≤ b ∧ b < a + 1 ∧
      s = (arcRootCount f a b : ℝ) / (f.natDegree : ℝ) - (b - a)} := by
  classical
  refine ⟨1, ?_⟩
  rintro _ ⟨a, b, hab, -, rfl⟩
  have hc : arcRootCount f a b ≤ f.natDegree :=
    (Multiset.card_le_card (Multiset.filter_le _ _)).trans f.card_roots'
  have hn : (0 : ℝ) < f.natDegree := by exact_mod_cast hf
  have hdiv : (arcRootCount f a b : ℝ) / f.natDegree ≤ 1 :=
    (div_le_one hn).2 (by exact_mod_cast hc)
  linarith

private theorem arc_le_discrepancy (f : ℂ[X]) (hf : 0 < f.natDegree)
    {a b : ℝ} (hab : a ≤ b) (hba : b < a + 1) :
    (arcRootCount f a b : ℝ) / f.natDegree - (b - a) ≤ angularDiscrepancy f :=
  le_csSup (discrepancy_bdd f hf) ⟨a, b, hab, hba, rfl⟩

private theorem circle_bound (f : ℂ[X]) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖f.eval z‖ ≤ unitCircleMaximum f := by
  have hcompact : IsCompact ((fun w : ℂ => ‖f.eval w‖) '' sphere 0 1) :=
    (isCompact_sphere _ _).image (by fun_prop)
  have heq : (fun w : ℂ => ‖f.eval w‖) '' sphere 0 1 =
      {s | ∃ w : ℂ, ‖w‖ = 1 ∧ s = ‖f.eval w‖} := by
    ext s
    simp [eq_comm]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => f.eval z)
    (U := ball 0 1) isBounded_ball
  · exact Differentiable.diffContOnCl (by fun_prop)
  · intro w hw
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
    exact le_csSup (heq ▸ hcompact.bddAbove) (heq ▸ mem_image_of_mem _ hw)
  · rw [closure_ball 0 one_ne_zero]
    simpa [mem_closedBall, dist_zero_right]

private noncomputable def phasor (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

@[simp] private theorem norm_phasor (x : ℝ) : ‖phasor x‖ = 1 := by
  simp [phasor, Complex.norm_exp]

private theorem phasor_add (x y : ℝ) : phasor (x + y) = phasor x * phasor y := by
  simp [phasor, add_mul, Complex.exp_add]

private theorem phasor_periodic : Function.Periodic phasor period := by
  intro x
  rw [phasor_add]
  simp [phasor, Complex.ofReal_mul, Complex.exp_two_pi_mul_I]

private theorem phasor_arg (z : ℂ) : ‖z‖ * phasor z.arg = z :=
  Complex.norm_mul_exp_arg_mul_I z

-- Radial projection decreases distances on the unit circle after normalization.
private theorem unit_distance_bound {z w : ℂ} (hz : ‖z‖ = 1) :
    ‖z - phasor w.arg‖ * Real.sqrt ‖w‖ ≤ ‖z - w‖ := by
  have hsq := Real.sq_sqrt (norm_nonneg w)
  have hu := norm_phasor w.arg
  have hw := phasor_arg w
  have hpow : (‖z - w‖ : ℝ) ^ 2 =
      ‖w‖ * ‖z - phasor w.arg‖ ^ 2 + (‖w‖ - 1) ^ 2 := by
    conv_lhs => rw [← hw]
    rw [← Complex.normSq_eq_norm_sq (z - (‖w‖ : ℂ) * phasor w.arg),
      ← Complex.normSq_eq_norm_sq (z - phasor w.arg)]
    simp only [Complex.normSq_sub, map_mul, Complex.conj_ofReal]
    simp [Complex.normSq_eq_norm_sq, hz, hu]
    ring
  apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [mul_pow, hsq, hpow]
  nlinarith [sq_nonneg (‖w‖ - 1)]

private noncomputable def projected (f : ℂ[X]) : ℂ[X] :=
  (f.roots.map (fun w => X - C (phasor w.arg))).prod

private theorem norm_prod_map (s : Multiset ℂ) (g : ℂ → ℂ) :
    ‖(s.map g).prod‖ = (s.map (fun x => ‖g x‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private theorem sqrt_prod_map (s : Multiset ℂ) :
    Real.sqrt ((s.map (fun x => ‖x‖)).prod) =
      (s.map (fun x => Real.sqrt ‖x‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Real.sqrt_mul (norm_nonneg _), ih]

private theorem projected_bound_boundary (f : ℂ[X]) (h0 : f.coeff 0 ≠ 0)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(projected f).eval z‖ ≤ ‖f.eval z‖ / Real.sqrt ‖f.coeff 0 * f.leadingCoeff‖ := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp at h0
  have hsplit := IsAlgClosed.splits f
  have hcoeff : Real.sqrt ‖f.coeff 0 * f.leadingCoeff‖ =
      ‖f.leadingCoeff‖ * (f.roots.map (fun w => Real.sqrt ‖w‖)).prod := by
    rw [hsplit.coeff_zero_eq_leadingCoeff_mul_prod_roots]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [mul_right_comm, ← sq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _), ← Multiset.map_id f.roots, norm_prod_map]
    simp only [Multiset.map_map, Function.comp_apply, id_eq, sqrt_prod_map]
  have hden : 0 < Real.sqrt ‖f.coeff 0 * f.leadingCoeff‖ :=
    Real.sqrt_pos.2 (norm_pos_iff.mpr (mul_ne_zero h0 (leadingCoeff_ne_zero.mpr hf)))
  apply (le_div_iff₀ hden).2
  rw [hcoeff, projected, eval_multiset_prod, hsplit.eval_eq_prod_roots]
  simp only [Multiset.map_map, Function.comp_apply, eval_sub, eval_X, eval_C,
    norm_mul, norm_prod_map]
  rw [mul_left_comm, ← Multiset.prod_map_mul]
  gcongr
  exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity)
    (fun _ _ => unit_distance_bound hz)

private theorem projected_bound (f : ℂ[X]) (h0 : f.coeff 0 ≠ 0)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(projected f).eval z‖ ≤ unitCircleMaximum f / Real.sqrt ‖f.coeff 0 * f.leadingCoeff‖ := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => (projected f).eval z)
    (U := ball 0 1) isBounded_ball
  · exact Differentiable.diffContOnCl (by fun_prop)
  · intro w hw
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
    have hw' : ‖w‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hw
    exact (projected_bound_boundary f h0 hw').trans
      (div_le_div_of_nonneg_right (circle_bound f hw'.le) (Real.sqrt_nonneg _))
  · rw [closure_ball 0 one_ne_zero]
    simpa [mem_closedBall, dist_zero_right]

private theorem continuous_phasor : Continuous phasor := by
  unfold phasor
  fun_prop

private theorem phasor_eq_one_iff {x : ℝ} :
    phasor x = 1 ↔ ∃ k : ℤ, x = (k : ℝ) * period := by
  rw [phasor, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.im hk
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

private theorem phasor_ne_one_on {t : ℝ} (ht : t ∈ Ioo 0 period) : phasor t ≠ 1 := by
  intro h
  obtain ⟨k, hk⟩ := phasor_eq_one_iff.mp h
  have h0 : (0 : ℝ) < k := by
    have := ht.1
    rw [hk] at this
    exact pos_of_mul_pos_left this period_pos.le
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by exact_mod_cast h0)
  have := mul_le_mul_of_nonneg_right h1 period_pos.le
  linarith [ht.2, hk]

private theorem circleMap_phasor (r t : ℝ) : circleMap (0 : ℂ) r t = (r : ℂ) * phasor t := by
  simp [circleMap, phasor, mul_comm]

private noncomputable def avg (g : ℝ → ℝ) : ℝ := (∫ x in 0..period, g x) / period

private theorem avg_re_of_holomorphic (F : ℂ → ℂ) {r : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (closedBall 0 r)) :
    avg (fun t => (F ((r : ℂ) * phasor t)).re) = (F 0).re := by
  have hF' : DiffContOnCl ℂ F (ball 0 |r|) := by
    rw [abs_of_pos hr]
    rw [← closure_ball 0 hr.ne'] at hF
    exact hF.diffContOnCl
  have hi : CircleIntegrable F 0 r :=
    (hF.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr.le
  have h := hF'.circleAverage
  have h' := congrArg Complex.reCLM h
  rw [← Complex.reCLM.circleAverage_comp_comm hi] at h'
  simpa [avg, Real.circleAverage_def, smul_eq_mul, div_eq_mul_inv, mul_comm,
    circleMap_phasor, Function.comp_def] using h'

private noncomputable def cayley (z : ℂ) : ℂ := (1 + z) / (1 - z)

private theorem cayley_re (z : ℂ) :
    (cayley z).re = (1 - ‖z‖ ^ 2) / Complex.normSq (1 - z) := by
  rw [cayley, Complex.div_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.normSq_apply]
  ring

private theorem cayley_im (z : ℂ) :
    (cayley z).im = 2 * z.im / Complex.normSq (1 - z) := by
  rw [cayley, Complex.div_im]
  simp
  ring

private theorem cayley_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (cayley z).re := by
  have hne : 1 - z ≠ 0 := by
    rintro h
    have := sub_eq_zero.mp h
    simp [← this] at hz
  rw [cayley_re]
  exact div_pos (by nlinarith [norm_nonneg z]) (Complex.normSq_pos.mpr hne)

private theorem cayley_at {z : ℂ} (hz : z ≠ 1) : DifferentiableAt ℂ cayley z := by
  unfold cayley
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.mpr hz.symm)

private noncomputable def cotHalf (t : ℝ) : ℝ := Real.sin t / (1 - Real.cos t)

private theorem cotHalf_measurable : Measurable cotHalf := by unfold cotHalf; fun_prop

private theorem cotHalf_reflect (t : ℝ) : cotHalf (period - t) = -cotHalf t := by
  simp [cotHalf, Real.sin_sub, Real.cos_sub, neg_div]

private theorem cayley_phasor (t : ℝ) : cayley (phasor t) = (cotHalf t : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [cayley_re]
  · have hn : Complex.normSq (1 - phasor t) = 2 * (1 - Real.cos t) := by
      rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq (phasor t)]
      simp [phasor, Complex.exp_ofReal_mul_I_re]
      ring
    rw [cayley_im, hn, show (phasor t).im = Real.sin t by simp [phasor, Complex.exp_ofReal_mul_I_im]]
    rw [Complex.mul_I_im, Complex.ofReal_re, cotHalf, mul_div_mul_left _ _ two_ne_zero]

private noncomputable def halfPlaneMap (x y : ℝ) (z : ℂ) : ℂ :=
  (x : ℂ) + (y : ℂ) * Complex.I * cayley z

private theorem halfPlaneMap_im (x y : ℝ) (z : ℂ) :
    (halfPlaneMap x y z).im = y * (cayley z).re := by
  simp [halfPlaneMap, Complex.mul_im]

private theorem halfPlaneMap_phasor (x y t : ℝ) :
    halfPlaneMap x y (phasor t) = ((x - y * cotHalf t : ℝ) : ℂ) := by
  rw [halfPlaneMap, cayley_phasor]
  push_cast
  ring_nf
  simp [Complex.I_sq, sub_eq_add_neg]

private noncomputable def smooth (y : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  avg (fun t => g (x - y * cotHalf t))

-- The Cayley map expresses the mean value at height y as an average on the real axis.
private theorem avg_halfPlane {F : ℂ → ℂ} {M x y : ℝ} (hy : 0 < y)
    (hd : ∀ z, 0 < z.im → DifferentiableAt ℂ F z)
    (hc : ContinuousOn (fun z => (F z).re) {z | 0 ≤ z.im})
    (hb : ∀ z, 0 ≤ z.im → |(F z).re| ≤ M) :
    smooth y (fun t : ℝ => (F (t : ℂ)).re) x = (F ((x : ℂ) + (y : ℂ) * Complex.I)).re := by
  let G := fun z => F (halfPlaneMap x y z)
  have hG (r : ℝ) (hr : r < 1) : DifferentiableOn ℂ G (closedBall 0 r) := by
    intro z hz
    have hz' : ‖z‖ < 1 := (by simpa using mem_closedBall_iff_norm.1 hz : ‖z‖ ≤ r).trans_lt hr
    have hne : z ≠ 1 := by rintro rfl; simp at hz'
    have hp : 0 < (halfPlaneMap x y z).im := by
      rw [halfPlaneMap_im]; exact mul_pos hy (cayley_pos hz')
    exact ((hd _ hp).comp z (((cayley_at hne).const_mul _).const_add _)).differentiableWithinAt
  have h₀ : G 0 = F ((x : ℂ) + (y : ℂ) * Complex.I) := by simp [G, halfPlaneMap, cayley]
  let L : Filter ℝ := 𝓝[<] (1 : ℝ)
  have hrL : ∀ᶠ r in L, 0 < r ∧ r < 1 :=
    (show ∀ᶠ r in L, 0 < r from nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)).and
      self_mem_nhdsWithin
  have hm (r : ℝ) (hr : 0 < r ∧ r < 1) :
      ∀ t, ((r : ℂ) * phasor t) ∈ closedBall (0 : ℂ) r := by
    intro t; simp [abs_of_pos hr.1]
  have hlimit :
      Tendsto (fun r : ℝ => avg (fun t => (G ((r : ℂ) * phasor t)).re)) L
        (𝓝 (smooth y (fun t : ℝ => (F (t : ℂ)).re) x)) := by
    unfold avg smooth
    apply Tendsto.div_const
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
      (intervalIntegrable_const) ?_
    · filter_upwards [hrL] with r hr
      have hh := ContinuousOn.comp (s := uIoc (0 : ℝ) period) (hG r hr.2).continuousOn
        (continuous_const.mul continuous_phasor).continuousOn (fun t _ => hm r hr t)
      exact (Complex.continuous_re.comp_continuousOn hh).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [hrL] with r hr
      exact ae_of_all _ fun t _ => hb _ (by
        have hnorm : ‖(r : ℂ) * phasor t‖ < 1 := by simpa [abs_of_pos hr.1] using hr.2
        rw [halfPlaneMap_im]
        exact (mul_pos hy (cayley_pos hnorm)).le)
    · rw [uIoc_of_le period_pos.le]
      have hI : Ioo (0 : ℝ) period =ᵐ[volume] Ioc 0 period := Ioo_ae_eq_Ioc
      filter_upwards [hI] with t ht ht'
      have ht₀ := phasor_ne_one_on (ht.mpr ht')
      have hlim : Tendsto (fun r : ℝ => halfPlaneMap x y ((r : ℂ) * phasor t)) L
          (𝓝 (((x - y * cotHalf t : ℝ) : ℂ))) := by
        rw [← halfPlaneMap_phasor]
        have hmap : ContinuousAt (halfPlaneMap x y) (phasor t) :=
          ((cayley_at ht₀).continuousAt.const_mul _).const_add _
        exact hmap.tendsto.comp (by
          simpa using (Complex.continuous_ofReal.continuousAt.tendsto.mono_left
            (show L ≤ 𝓝 (1 : ℝ) from nhdsWithin_le_nhds)).mul_const (phasor t))
      apply (hc _ (by simp)).tendsto.comp
      refine tendsto_nhdsWithin_iff.mpr ⟨hlim, ?_⟩
      filter_upwards [hrL] with r hr
      have hnorm : ‖(r : ℂ) * phasor t‖ < 1 := by simpa [abs_of_pos hr.1] using hr.2
      rw [halfPlaneMap_im]
      exact (mul_pos hy (cayley_pos hnorm)).le
  have heq : ∀ᶠ r : ℝ in L, avg (fun t => (G ((r : ℂ) * phasor t)).re) = (G 0).re := by
    filter_upwards [hrL] with r hr
    exact avg_re_of_holomorphic _ hr.1 (hG _ hr.2)
  have hc' : Tendsto (fun r : ℝ => avg (fun t => (G ((r : ℂ) * phasor t)).re)) L (𝓝 (G 0).re) :=
    tendsto_const_nhds.congr' (heq.mono fun _ hr => hr.symm)
  exact (tendsto_nhds_unique hlimit hc').trans (congrArg Complex.re h₀)

private noncomputable abbrev onePeriod := (volume : Measure ℝ).restrict (Ioc 0 period)

private theorem avg_eq (g : ℝ → ℝ) : avg g = (∫ t, g t ∂onePeriod) / period := by
  rw [avg, intervalIntegral.integral_of_le period_pos.le]

private theorem int_bounded {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ t, |g t| ≤ M) :
    Integrable g onePeriod :=
  (integrable_const M).mono' hg.aestronglyMeasurable (ae_of_all _ hM)

private theorem int_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g onePeriod :=
  (hg.intervalIntegrable (μ := volume) 0 period).1

private theorem smooth_meas (y : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (smooth y g) := by
  have hh : Measurable (Function.uncurry (fun x t => g (x - y * cotHalf t))) :=
    hg.comp (measurable_fst.sub ((cotHalf_measurable.comp measurable_snd).const_mul y))
  have h : smooth y g = fun x => (∫ t, g (x - y * cotHalf t) ∂onePeriod) / period :=
    funext fun x => avg_eq _
  rw [h]
  exact (hh.stronglyMeasurable.integral_prod_right' (ν := onePeriod)).measurable.div_const period

private theorem int_smooth_integrand {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ t, |g t| ≤ M) (x y : ℝ) :
    Integrable (fun t => g (x - y * cotHalf t)) onePeriod :=
  int_bounded (hg.comp ((cotHalf_measurable.const_mul y).const_sub x)) (fun _ => hM _)

private theorem avg_mono {f g : ℝ → ℝ} (hf : Integrable f onePeriod)
    (hg : Integrable g onePeriod) (h : f ≤ᵐ[onePeriod] g) : avg f ≤ avg g := by
  rw [avg_eq, avg_eq]
  exact div_le_div_of_nonneg_right (integral_mono_ae hf hg h) period_pos.le

private noncomputable def bump (R t : ℝ) : ℝ := Real.sqrt (R ^ 2 - t ^ 2)

private theorem continuous_bump (R : ℝ) : Continuous (bump R) := by unfold bump; fun_prop

private theorem bump_abs (R t : ℝ) : bump R |t| = bump R t := by simp [bump, sq_abs]

private theorem bump_le {R : ℝ} (hR : 0 ≤ R) (t : ℝ) : bump R t ≤ R := by
  unfold bump
  calc
    _ ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = _ := Real.sqrt_sq hR

private theorem bump_mono (R : ℝ) {s t : ℝ} (h : |s| ≤ |t|) : bump R t ≤ bump R s := by
  apply Real.sqrt_le_sqrt
  nlinarith [sq_abs s, sq_abs t, abs_nonneg s, abs_nonneg t]

-- The real part is a bounded harmonic extension of the semicircle.
private noncomputable def bumpHol (R : ℝ) (z : ℂ) : ℂ :=
  Complex.sqrt ((R : ℂ) ^ 2 - z ^ 2) + z * Complex.I

private theorem bumpHol_re (R : ℝ) (z : ℂ) :
    (bumpHol R z).re =
      Real.sqrt ((‖(R : ℂ) ^ 2 - z ^ 2‖ + (R ^ 2 - z.re ^ 2 + z.im ^ 2)) / 2) - z.im := by
  have hre : ((R : ℂ) ^ 2 - z ^ 2).re = R ^ 2 - z.re ^ 2 + z.im ^ 2 := by
    simp [pow_two, Complex.mul_re]
    ring
  rw [bumpHol, Complex.add_re, Complex.mul_I_re, Complex.sqrt, Complex.cpow_inv_two_re, hre]
  rfl

private theorem bumpHol_re_real (R t : ℝ) : (bumpHol R (t : ℂ)).re = bump R t := by
  simp [bumpHol, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.re_sqrt_ofReal, bump]

private theorem bumpHol_differentiable (R : ℝ) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (bumpHol R) z := by
  have hs : (R : ℂ) ^ 2 - z ^ 2 ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases h : z.re = 0
    · left
      simp [pow_two, Complex.mul_re, h]
      nlinarith [sq_nonneg R]
    · right
      simp [pow_two, Complex.mul_im, h, hz.ne', mul_comm]
  have hh : DifferentiableAt ℂ (fun w : ℂ => (R : ℂ) ^ 2 - w ^ 2) z := by fun_prop
  have hi : DifferentiableAt ℂ (fun w : ℂ => w * Complex.I) z := by fun_prop
  exact ((Complex.differentiableAt_sqrt hs).comp z hh).add hi

private theorem bumpHol_bounds {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : 0 ≤ z.im) :
    0 ≤ (bumpHol R z).re ∧ (bumpHol R z).re ≤ R := by
  have hnorm := Complex.sq_norm_sub_sq_re z
  have hz2 : ‖z ^ 2‖ = ‖z‖ ^ 2 := by rw [pow_two, norm_mul, pow_two]
  have hR2 : ‖(R : ℂ) ^ 2‖ = R ^ 2 := by rw [pow_two, norm_mul, Complex.norm_of_nonneg hR.le, pow_two]
  have hlow : ‖z‖ ^ 2 - R ^ 2 ≤ ‖(R : ℂ) ^ 2 - z ^ 2‖ := by
    rw [← hz2, ← hR2, norm_sub_rev]
    exact norm_sub_norm_le _ _
  have hhigh : ‖(R : ℂ) ^ 2 - z ^ 2‖ ≤ R ^ 2 + ‖z‖ ^ 2 := by
    rw [← hR2, ← hz2]
    exact norm_sub_le _ _
  rw [bumpHol_re]
  constructor
  · have h := Real.sqrt_le_sqrt (show z.im ^ 2 ≤
        (‖(R : ℂ) ^ 2 - z ^ 2‖ + (R ^ 2 - z.re ^ 2 + z.im ^ 2)) / 2 by linarith)
    rw [Real.sqrt_sq hz] at h
    linarith
  · have h := Real.sqrt_le_sqrt (show
        (‖(R : ℂ) ^ 2 - z ^ 2‖ + (R ^ 2 - z.re ^ 2 + z.im ^ 2)) / 2 ≤ (R + z.im) ^ 2 by
          nlinarith [mul_nonneg hR.le hz])
    rw [Real.sqrt_sq (by positivity)] at h
    linarith

private theorem bump_smooth {R y : ℝ} (hR : 0 < R) (hy : 0 < y) (x : ℝ) :
    bump R x - y ≤ smooth y (bump R) x := by
  have hc : Continuous (fun z => (bumpHol R z).re) := by
    simp_rw [bumpHol_re]
    fun_prop
  have h := avg_halfPlane hy (fun z hz => bumpHol_differentiable R hz) hc.continuousOn
    (M := R) (x := x) (fun z hz => by
      obtain ⟨hl, hh⟩ := bumpHol_bounds hR hz
      rwa [abs_of_nonneg hl])
  simp_rw [bumpHol_re_real] at h
  rw [h, bumpHol_re]
  apply sub_le_sub
  · apply Real.sqrt_le_sqrt
    have hh := Complex.re_le_norm ((R : ℂ) ^ 2 - ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2)
    simp [Complex.sub_re, Complex.add_re, Complex.add_im, pow_two, Complex.mul_re] at hh ⊢
    nlinarith [sq_nonneg y]
  · simp

private def periodicArc (A B : ℝ) : Set ℝ :=
  (fun t : ℝ => (t : AddCircle period)) ⁻¹' ((fun t : ℝ => (t : AddCircle period)) '' Icc A B)

private theorem mem_periodicArc {A B t : ℝ} :
    t ∈ periodicArc A B ↔ ∃ k : ℤ, t + (k : ℝ) * period ∈ Icc A B := by
  change (∃ u ∈ Icc A B, (u : AddCircle period) = t) ↔ _
  simp only [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
  constructor
  · rintro ⟨u, hu, k, hk⟩
    exact ⟨k, (show t + (k : ℝ) * period = u by linarith) ▸ hu⟩
  · rintro ⟨k, hk⟩
    exact ⟨_, hk, k, by ring⟩

private theorem periodicArc_closed (A B : ℝ) : IsClosed (periodicArc A B) :=
  ((isCompact_Icc.image (AddCircle.continuous_mk' period)).isClosed).preimage
    (AddCircle.continuous_mk' period)

private theorem periodicArc_mem {A B t : ℝ} (h : t ∈ Icc A B) : t ∈ periodicArc A B :=
  mem_periodicArc.mpr ⟨0, by simpa⟩

private noncomputable def arcMajorant (A B R t : ℝ) :=
  bump R (infDist t (periodicArc A B))

private theorem arcMajorant_cont (A B R : ℝ) : Continuous (arcMajorant A B R) :=
  (continuous_bump R).comp (continuous_infDist_pt _)

private theorem arcMajorant_periodic (A B R : ℝ) : Function.Periodic (arcMajorant A B R) period := by
  have h : (fun t : ℝ => t + period) '' periodicArc A B = periodicArc A B := by
    ext x
    simp only [mem_image, mem_periodicArc]
    constructor
    · rintro ⟨t, ⟨k, hk⟩, rfl⟩
      refine ⟨k - 1, ?_⟩
      convert hk using 1
      push_cast
      ring
    · rintro ⟨k, hk⟩
      refine ⟨x - period, ⟨k + 1, ?_⟩, by ring⟩
      convert hk using 1
      push_cast
      ring
  intro t
  unfold arcMajorant
  congr 1
  conv_lhs => rw [← h]
  exact infDist_image (isometry_add_right period)

private theorem arcMajorant_of_mem {A B R t : ℝ} (hR : 0 ≤ R) (ht : t ∈ periodicArc A B) :
    arcMajorant A B R t = R := by
  simp [arcMajorant, infDist_zero_of_mem ht, bump, Real.sqrt_sq hR]

private theorem arcMajorant_nearest {A B R t : ℝ} (hAB : A ≤ B) :
    ∃ c ∈ periodicArc A B, arcMajorant A B R t = bump R (t - c) := by
  obtain ⟨c, hc, heq⟩ := (periodicArc_closed A B).exists_infDist_eq_dist
    ⟨A, periodicArc_mem ⟨le_rfl, hAB⟩⟩ t
  exact ⟨c, hc, by rw [arcMajorant, heq, Real.dist_eq, bump_abs]⟩

private theorem arcMajorant_dominates {A B R c : ℝ} (hc : c ∈ periodicArc A B) (t : ℝ) :
    bump R (t - c) ≤ arcMajorant A B R t := by
  apply bump_mono
  rw [abs_of_nonneg infDist_nonneg, ← Real.dist_eq]
  exact infDist_le_dist_of_mem hc

-- A semicircle centered at the closest point of the periodic arc touches the majorant.
private theorem arcMajorant_smooth {A B R y : ℝ} (hAB : A ≤ B)
    (hR : 0 < R) (hy : 0 < y) (t : ℝ) :
    arcMajorant A B R t - y ≤ smooth y (arcMajorant A B R) t := by
  obtain ⟨c, hc, htc⟩ := arcMajorant_nearest (R := R) (t := t) hAB
  rw [htc]
  apply (bump_smooth hR hy (t - c)).trans
  unfold smooth
  rw [show (fun x => bump R (t - c - y * cotHalf x)) = (fun x => bump R (t - y * cotHalf x - c)) by
    funext x; congr 1; ring]
  have hb (x : ℝ) : |bump R x| ≤ R := by
    rw [abs_of_nonneg (show 0 ≤ bump R x from Real.sqrt_nonneg _)]
    exact bump_le hR.le x
  apply avg_mono
  · exact int_smooth_integrand
      ((continuous_bump R).comp (continuous_id.sub continuous_const)).measurable
      (M := R) (fun x => hb (x - c)) t y
  · exact int_smooth_integrand (arcMajorant_cont A B R).measurable
      (M := R) (fun x => hb (infDist x (periodicArc A B))) t y
  · exact ae_of_all _ fun x => arcMajorant_dominates hc _

private theorem bump_integral {R : ℝ} (hR : 0 < R) :
    (∫ x in - R..R, bump R x) = π * R ^ 2 / 2 := by
  have h := intervalIntegral.integral_comp_mul_left
    (a := -1) (b := 1) (bump R) hR.ne'
  simp only [mul_neg, mul_one, smul_eq_mul] at h
  have h' (x : ℝ) : bump R (R * x) = R * Real.sqrt (1 - x ^ 2) := by
    rw [bump, show R ^ 2 - (R * x) ^ 2 = R ^ 2 * (1 - x ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR.le]
  simp_rw [h', intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq] at h
  field_simp [hR.ne'] at h
  linarith

private theorem arcMajorant_integral {A B R : ℝ} (hab : A ≤ B) (hba : B < A + period)
    (hR : 0 < R) :
    avg (arcMajorant A B R) ≤ R * ((B - A) / period) + R ^ 2 / 4 := by
  let g := arcMajorant A B R
  have hgc := arcMajorant_cont A B R
  have hgl (x : ℝ) (hx : x ∈ Icc A B) : g x = R := arcMajorant_of_mem hR.le (periodicArc_mem hx)
  have hgr (x : ℝ) (hx : x ∈ Icc B (A + period)) :
      g x ≤ bump R (x - B) + bump R (x - (A + period)) := by
    obtain ⟨c, hc, heq⟩ := arcMajorant_nearest (R := R) (t := x) hab
    obtain ⟨k, hk⟩ := mem_periodicArc.mp hc
    have hsplit : c ≤ B ∨ A + period ≤ c := by
      rcases le_or_gt 0 k with h | h
      · left
        have h' : (0 : ℝ) ≤ k := by exact_mod_cast h
        linarith [hk.2, mul_nonneg h' period_pos.le]
      · right
        have h' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        have := mul_le_mul_of_nonneg_right h' period_pos.le
        linarith [hk.1]
    change arcMajorant A B R x ≤ _
    rw [heq]
    rcases hsplit with h | h
    · apply (bump_mono R (s := x - B) (t := x - c) (by
        rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith [hx.1])]
        linarith)).trans
      exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    · apply (bump_mono R (s := x - (A + period)) (t := x - c) (by
        rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith [hx.2])]
        linarith)).trans
      exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hhalf : (∫ x in 0..R, bump R x) = π * R ^ 2 / 4 := by
    have h := bump_integral hR
    have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := R) (bump R) 0
    have hneg (x : ℝ) : bump R (-x) = bump R x := by simp [bump]
    simp only [zero_sub, sub_zero, hneg] at he
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      ((continuous_bump R).intervalIntegrable _ _) ((continuous_bump R).intervalIntegrable _ _)] at h
    rw [← he] at h
    linarith
  have htail (u : ℝ) (hu : 0 ≤ u) : (∫ x in 0..u, bump R x) ≤ π * R ^ 2 / 4 := by
    rw [← hhalf]
    rcases le_or_gt u R with h | h
    · exact intervalIntegral.integral_mono_interval (le_refl 0) hu h
        (ae_of_all _ fun x => show 0 ≤ bump R x from Real.sqrt_nonneg _) ((continuous_bump R).intervalIntegrable _ _)
    · rw [← intervalIntegral.integral_add_adjacent_intervals (b := R)
        ((continuous_bump R).intervalIntegrable _ _) ((continuous_bump R).intervalIntegrable _ _)]
      have hz : (∫ x in R..u, bump R x) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun x hx => ?_)]
        · simp
        · rw [uIcc_of_le h.le] at hx
          exact Real.sqrt_eq_zero_of_nonpos (by nlinarith [hx.1])
      simp [hz]
  have hi : (∫ x in A..B, g x) = R * (B - A) := by
    rw [intervalIntegral.integral_congr (fun x hx => hgl x (uIcc_of_le hab ▸ hx))]
    simp; ring
  have hj : (∫ x in B..(A + period), g x) ≤ π * R ^ 2 / 2 := by
    have h₁ := intervalIntegral.integral_mono_on (μ := volume) hba.le (hgc.intervalIntegrable _ _)
      ((((continuous_bump R).comp (continuous_id.sub continuous_const)).add
        ((continuous_bump R).comp (continuous_id.sub continuous_const))).intervalIntegrable _ _) hgr
    have h₂ : (∫ x in B..(A + period), bump R (x - B) + bump R (x - (A + period))) =
        2 * ∫ x in 0..(A + period - B), bump R x := by
      have hc (z : ℝ) : Continuous (fun x => bump R (x - z)) :=
        (continuous_bump R).comp (continuous_id.sub continuous_const)
      rw [intervalIntegral.integral_add ((hc B).intervalIntegrable _ _)
        ((hc (A + period)).intervalIntegrable _ _)]
      have hl := intervalIntegral.integral_comp_add_left (a := B) (b := A + period) (bump R) (-B)
      have hr := intervalIntegral.integral_comp_sub_left (a := B) (b := A + period) (bump R) (A + period)
      simp only [neg_add_cancel, sub_self] at hl hr
      have hh (x : ℝ) : bump R (A + period - x) = bump R (x - (A + period)) := by unfold bump; ring_nf
      simp_rw [hh] at hr
      rw [show - B + (A + period) = A + period - B by ring] at hl
      have hcomm (x : ℝ) : -B + x = x - B := by ring
      simp_rw [hcomm] at hl
      rw [hl, hr]
      ring
    change (∫ x in B..(A + period), g x) ≤
      (∫ x in B..(A + period), bump R (x - B) + bump R (x - (A + period))) at h₁
    rw [h₂] at h₁
    linarith [htail _ (by linarith : 0 ≤ A + period - B)]
  unfold avg
  rw [show (∫ x in 0..period, arcMajorant A B R x) = ∫ x in A..A + period, g x by
    simpa using (arcMajorant_periodic A B R).intervalIntegral_add_eq 0 A]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := B)
    (hgc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _), hi]
  apply (div_le_iff₀ period_pos).2
  calc
    R * (B - A) + (∫ x in B..(A + period), g x) ≤ R * (B - A) + π * R ^ 2 / 2 := add_le_add_right hj _
    _ = _ := by field_simp [Real.pi_ne_zero]; ring

private theorem avg_const (c : ℝ) : avg (fun _ => c) = c := by
  simp [avg, mul_comm]

private theorem avg_add {f g : ℝ → ℝ} (hf : Integrable f onePeriod) (hg : Integrable g onePeriod) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg_eq, integral_add hf hg, add_div]

private theorem avg_sub {f g : ℝ → ℝ} (hf : Integrable f onePeriod) (hg : Integrable g onePeriod) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg_eq, integral_sub hf hg, sub_div]

private theorem avg_scale (g : ℝ → ℝ) (c : ℝ) :
    avg (fun x => c * g x) = c * avg g := by
  simp only [avg, intervalIntegral.integral_const_mul, mul_div_assoc]

private theorem avg_shift {g : ℝ → ℝ} (hg : Function.Periodic g period) (d : ℝ) :
    avg (fun x => g (x + d)) = avg g := by
  unfold avg
  simp only [add_comm _ d]
  rw [intervalIntegral.integral_comp_add_left, add_zero]
  congr 1
  simpa using hg.intervalIntegral_add_eq d 0

private theorem avg_reflect (g : ℝ → ℝ) : avg (fun x => g (period - x)) = avg g := by
  simp only [avg, intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]

private theorem avg_swap {k : ℝ → ℝ → ℝ} (hk : Measurable (Function.uncurry k))
    {M : ℝ} (hM : ∀ x t, |k x t| ≤ M) :
    avg (fun x => avg (k x)) = avg (fun t => avg (fun x => k x t)) := by
  have hi : Integrable (Function.uncurry k) (onePeriod.prod onePeriod) :=
    (integrable_const M).mono' hk.aestronglyMeasurable (ae_of_all _ fun p => hM p.1 p.2)
  simp only [avg_eq, div_eq_mul_inv, integral_mul_const, integral_integral_swap hi]

private theorem smooth_dual {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfp : Function.Periodic f period) (hgp : Function.Periodic g period)
    {F G : ℝ} (hF : ∀ x, |f x| ≤ F) (hG : ∀ x, |g x| ≤ G) (y : ℝ) :
    avg (fun x => f x * smooth y g x) = avg (fun x => g x * smooth y f x) := by
  let k := fun x t => f x * g (x - y * cotHalf t)
  have he (t : ℝ) : avg (fun x => k x t) =
      avg (fun x => g x * f (x + y * cotHalf t)) := by
    have hp : Function.Periodic (fun x => k x t) period := by
      intro x
      dsimp [k]
      rw [hfp x, show x + period - y * cotHalf t = x - y * cotHalf t + period by ring, hgp]
    rw [← avg_shift hp (y * cotHalf t)]
    congr 1
    funext x
    simp [k, mul_comm]
  have hme : Measurable (Function.uncurry k) :=
    (hf.comp measurable_fst).mul
      (hg.comp (measurable_fst.sub ((cotHalf_measurable.comp measurable_snd).const_mul y)))
  have hb (x t : ℝ) : |k x t| ≤ F * G := by
    rw [show k x t = f x * g (x - y * cotHalf t) from rfl, abs_mul]
    exact mul_le_mul (hF x) (hG _) (abs_nonneg _) ((abs_nonneg _).trans (hF x))
  calc
    _ = avg (fun x => avg (k x)) := by simp only [smooth, k, avg_scale]
    _ = avg (fun t => avg (fun x => k x t)) := avg_swap hme hb
    _ = avg (fun t => avg (fun x => g x * f (x + y * cotHalf t))) := by simp_rw [he]
    _ = avg (fun t => avg (fun x => g x * f (x - y * cotHalf t))) := by
      rw [← avg_reflect (fun t => avg (fun x => g x * f (x + y * cotHalf t)))]
      simp only [cotHalf_reflect, mul_neg, ← sub_eq_add_neg]
    _ = _ := by
      let k' := fun x t => g x * f (x - y * cotHalf t)
      have hm' : Measurable (Function.uncurry k') := (hg.comp measurable_fst).mul
          (hf.comp (measurable_fst.sub ((cotHalf_measurable.comp measurable_snd).const_mul y)))
      have hb' (x t : ℝ) : |k' x t| ≤ G * F := by
        change |g x * f (x - y * cotHalf t)| ≤ _
        rw [abs_mul]
        exact mul_le_mul (hG x) (hF _) (abs_nonneg _) ((abs_nonneg _).trans (hG x))
      rw [← avg_swap hm' hb']
      simp only [smooth, k', avg_scale]

private theorem smooth_bound {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ x, |g x| ≤ M) (y x : ℝ) : |smooth y g x| ≤ M := by
  unfold smooth
  rw [avg_eq, abs_div, abs_of_pos period_pos, div_le_iff₀ period_pos]
  calc
    _ ≤ ∫ t, |g (x - y * cotHalf t)| ∂onePeriod := abs_integral_le_integral_abs
    _ ≤ ∫ _ : ℝ, M ∂onePeriod :=
      integral_mono ((int_smooth_integrand hg hM x y).abs) (integrable_const _) (fun t => hM _)
    _ = _ := by simp [onePeriod, Real.pi_pos.le, mul_comm]

private theorem smooth_mean {g : ℝ → ℝ} (hg : Measurable g) (hp : Function.Periodic g period)
    {M : ℝ} (hM : ∀ x, |g x| ≤ M) (y : ℝ) : avg (smooth y g) = avg g := by
  have h := smooth_dual (f := fun _ => 1) (g := g) measurable_const hg
    (fun _ => rfl) hp (F := 1) (by simp) hM y
  change avg (fun x => avg (fun t => g (x - y * cotHalf t))) = avg g
  simpa [smooth, avg_const] using h

private theorem radial_dist_sq {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (r : ℝ) :
    ‖(r : ℂ) * v - w‖ ^ 2 = r * ‖v - w‖ ^ 2 + (1 - r) ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal]
  simp [Complex.normSq_eq_norm_sq, hv, hw, Complex.mul_re, Complex.mul_im]
  ring

private theorem radial_dist {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (r : ℝ) :
    ‖(r : ℂ) * v - w‖ = ‖v - (r : ℂ) * w‖ := by
  have h := radial_dist_sq hv hw r
  have h' := radial_dist_sq hw hv r
  rw [norm_sub_rev w v, norm_sub_rev ((r : ℂ) * w) v] at h'
  nlinarith [norm_nonneg ((r : ℂ) * v - w), norm_nonneg (v - (r : ℂ) * w)]

private noncomputable def logRad (s θ x : ℝ) : ℝ :=
  Real.log ‖phasor x - (Real.exp (-s) : ℂ) * phasor θ‖

private theorem norm_exp_mul_phasor (s θ : ℝ) :
    ‖(Real.exp (-s) : ℂ) * phasor θ‖ = Real.exp (-s) := by
  rw [norm_mul, norm_phasor, mul_one, Complex.norm_of_nonneg (Real.exp_pos _).le]

private theorem logRad_nonzero {s : ℝ} (hs : 0 < s) (θ x : ℝ) :
    phasor x - (Real.exp (-s) : ℂ) * phasor θ ≠ 0 := by
  intro he
  have he' := congrArg norm (sub_eq_zero.mp he)
  rw [norm_phasor, norm_exp_mul_phasor] at he'
  have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  linarith

private theorem logRad_cont {s : ℝ} (hs : 0 < s) (θ : ℝ) : Continuous (logRad s θ) := by
  have hc : Continuous (fun x => ‖phasor x - (Real.exp (-s) : ℂ) * phasor θ‖) :=
    (continuous_phasor.sub continuous_const).norm
  exact hc.log fun x => norm_ne_zero_iff.mpr (logRad_nonzero hs θ x)

private theorem logRad_periodic (s θ : ℝ) : Function.Periodic (logRad s θ) period := by
  intro x; simp [logRad, phasor_periodic x]

private theorem logRad_int (s θ : ℝ) : Integrable (logRad s θ) onePeriod := by
  have h := circleIntegrable_log_norm_sub_const (c := 0) (a := (Real.exp (-s) : ℂ) * phasor θ) 1
  have hi := h.1
  simp only [circleMap_phasor, Complex.ofReal_one, one_mul] at hi
  exact hi

private theorem logRad_mean {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) : avg (logRad s θ) = 0 := by
  by_cases h : s = 0
  · subst s
    have he := circleAverage_log_norm_sub_const₁ (norm_phasor θ)
    simpa [logRad, avg, Real.circleAverage_def, smul_eq_mul, div_eq_mul_inv, mul_comm,
      circleMap_phasor] using he
  · have hb : ‖(Real.exp (-s) : ℂ) * phasor θ‖ < 1 := by
      rw [norm_exp_mul_phasor, Real.exp_lt_one_iff]
      exact neg_lt_zero.mpr (lt_of_le_of_ne hs (Ne.symm h))
    have he := circleAverage_log_norm_sub_const₀ hb
    simpa [logRad, avg, Real.circleAverage_def, smul_eq_mul, div_eq_mul_inv, mul_comm,
      circleMap_phasor] using he

private theorem logRad_upper {s : ℝ} (hs : 0 < s) (θ x : ℝ) : logRad s θ x ≤ Real.log 2 := by
  apply Real.log_le_log (norm_pos_iff.mpr (logRad_nonzero hs θ x))
  have hl := norm_sub_le (phasor x) ((Real.exp (-s) : ℂ) * phasor θ)
  have hr := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  rw [norm_phasor, norm_exp_mul_phasor] at hl
  linarith

private theorem logRad_lower {s : ℝ} (hs : 0 < s) (θ x : ℝ) :
    Real.log (1 - Real.exp (-s)) ≤ logRad s θ x := by
  have hr := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  apply Real.log_le_log (sub_pos.mpr hr)
  simpa only [norm_phasor, norm_exp_mul_phasor] using
    norm_sub_norm_le (phasor x) ((Real.exp (-s) : ℂ) * phasor θ)

private theorem logRad_bound {s : ℝ} (hs : 0 < s) (θ x : ℝ) :
    |logRad s θ x| ≤ max (Real.log 2) (-Real.log (1 - Real.exp (-s))) := by
  rw [abs_le]
  exact ⟨(neg_le_neg (le_max_right _ _)).trans (by simpa using logRad_lower hs θ x),
    (logRad_upper hs θ x).trans (le_max_left _ _)⟩

private theorem logRad_smooth {s y : ℝ} (hs : 0 < s) (hy : 0 < y) (θ x : ℝ) :
    smooth y (logRad s θ) x = logRad (s + y) θ x := by
  let F := fun w : ℂ => Complex.log (1 - Complex.exp (((-s : ℝ) : ℂ) + (w - (θ : ℂ)) * Complex.I))
  have hterm (w : ℂ) :
      Complex.exp (((-s : ℝ) : ℂ) + (w - (θ : ℂ)) * Complex.I) =
      (Real.exp (-(s + w.im)) : ℂ) * phasor (w.re - θ) := by
    rw [Complex.ofReal_exp, phasor, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    ring
  have hnorm (w : ℂ) : ‖Complex.exp (((-s : ℝ) : ℂ) + (w - (θ : ℂ)) * Complex.I)‖ =
      Real.exp (-(s + w.im)) := by
    rw [hterm]
    exact norm_exp_mul_phasor _ _
  have hre (w : ℂ) : (F w).re = logRad (s + w.im) θ w.re := by
    dsimp only [F]
    rw [Complex.log_re, hterm, logRad, ← radial_dist (norm_phasor _) (norm_phasor _)]
    have he : phasor (w.re - θ) * phasor θ = phasor w.re := by
      rw [← phasor_add, sub_add_cancel]
    calc
      _ = Real.log ‖(1 - (Real.exp (-(s + w.im)) : ℂ) * phasor (w.re - θ)) * phasor θ‖ := by
        rw [Complex.norm_mul, norm_phasor, mul_one]
      _ = _ := by rw [sub_mul, one_mul, mul_assoc, he, norm_sub_rev]
  have hslit (w : ℂ) (hw : 0 ≤ w.im) :
      1 - Complex.exp (((-s : ℝ) : ℂ) + (w - (θ : ℂ)) * Complex.I) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [Complex.sub_re, Complex.one_re]
    have h := Complex.re_le_norm (Complex.exp (((-s : ℝ) : ℂ) + (w - (θ : ℂ)) * Complex.I))
    rw [hnorm] at h
    linarith [Real.exp_lt_one_iff.mpr (show - (s + w.im) < 0 by linarith)]
  have hd' (w : ℂ) (hw : 0 ≤ w.im) : DifferentiableAt ℂ F w := by
    exact (show DifferentiableAt ℂ (fun w : ℂ =>
      1 - Complex.exp (((-s : ℝ) : ℂ) + (w - (θ : ℂ)) * Complex.I)) w by fun_prop).clog (hslit w hw)
  have hc : ContinuousOn (fun w : ℂ => (F w).re) {w | 0 ≤ w.im} :=
    fun w hw => (Complex.continuous_re.continuousAt.comp (hd' w hw).continuousAt).continuousWithinAt
  have h := avg_halfPlane hy (fun w hw => hd' w hw.le) hc (x := x)
    (M := max (Real.log 2) (-Real.log (1 - Real.exp (-s)))) (fun w hw => by
      rw [hre]
      apply (logRad_bound (show 0 < s + w.im by linarith) θ w.re).trans
      apply max_le_max le_rfl
      apply neg_le_neg
      apply Real.log_le_log
      · exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      · gcongr
        linarith [show 0 ≤ w.im from hw])
  simpa [hre] using h

private theorem ae_phasor_ne (θ : ℝ) : ∀ᵐ x ∂onePeriod, phasor x ≠ phasor θ := by
  apply ae_restrict_of_ae
  have hc : {x : ℝ | phasor x = phasor θ}.Countable := by
    refine (countable_range fun k : ℤ => θ + (k : ℝ) * period).mono ?_
    intro x hx
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hx
    refine ⟨k, ?_⟩
    simpa [Complex.mul_im] using (congrArg Complex.im hk).symm
  apply ae_iff.mpr
  simpa only [not_not] using hc.measure_zero volume

private theorem logRad_step {s θ x : ℝ} (hx : phasor x ≠ phasor θ) :
    logRad s θ x - logRad 0 θ x + s / 2 =
      Real.log (1 + (1 - Real.exp (-s)) ^ 2/
        (Real.exp (-s) * ‖phasor x - phasor θ‖ ^ 2)) / 2 := by
  have hD : 0 < ‖phasor x - phasor θ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have he := Real.exp_pos (-s)
  have hspec : ‖phasor x - (Real.exp (-s) : ℂ) * phasor θ‖ ^ 2 =
      (Real.exp (-s) * ‖phasor x - phasor θ‖ ^ 2) *
        (1 + (1 - Real.exp (-s)) ^ 2 / (Real.exp (-s) * ‖phasor x - phasor θ‖ ^ 2)) := by
    rw [← radial_dist (norm_phasor x) (norm_phasor θ),
      radial_dist_sq (norm_phasor x) (norm_phasor θ)]
    field_simp [he.ne', hD.ne']
  have ht := congrArg Real.log hspec
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul he.ne' (by positivity), Real.log_exp, Real.log_pow] at ht
  simp only [logRad, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
  linarith

private theorem logRad_tendsto {s θ : ℝ} (hs : 0 ≤ s)
    {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    Tendsto (fun y : ℝ => avg (fun x => g x * logRad (s + y) θ x)) (𝓝[>] 0)
      (𝓝 (avg (fun x => g x * logRad s θ x))) := by
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hy : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y ∧ y < 1 :=
    (show ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y from self_mem_nhdsWithin).and
      (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  have hstep : ∀ᵐ x ∂onePeriod, phasor x ≠ phasor θ := ae_phasor_ne θ
  have heq (y : ℝ) : avg (fun x => g x * logRad (s + y) θ x) =
      (∫ x, g x * logRad (s + y) θ x ∂onePeriod) / period := avg_eq _
  simp_rw [heq, avg_eq]
  apply Tendsto.div_const
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => M * (|logRad 0 θ x| + (s + 1) / 2 + Real.log 2)) ?_ ?_ ?_ ?_
  · filter_upwards [hy] with y hy'
    exact (hg.mul (logRad_cont (by linarith [hy'.1]) θ).measurable).aestronglyMeasurable
  · filter_upwards [hy] with y hy'
    filter_upwards [hstep] with x hx
    have hu := logRad_upper (by linarith [hy'.1] : 0 < s + y) θ x
    have hl := logRad_step (s := s + y) hx
    have hpos : 0 ≤ Real.log (1 + (1 - Real.exp (-(s + y))) ^ 2/
        (Real.exp (-(s + y)) * ‖phasor x - phasor θ‖ ^ 2)) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    rw [Real.norm_eq_abs, abs_mul]
    apply mul_le_mul (hM x) _ (abs_nonneg _) hM₀
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (logRad 0 θ x), abs_nonneg (logRad 0 θ x),
      Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2), hy'.2]
  · exact (((logRad_int 0 θ).abs.add (integrable_const _)).add (integrable_const _)).const_mul _
  · filter_upwards [hstep] with x hx
    have hz : phasor x - (Real.exp (-s) : ℂ) * phasor θ ≠ 0 := by
      rcases eq_or_lt_of_le hs with rfl | hs
      · simpa using sub_ne_zero.mpr hx
      · exact logRad_nonzero hs θ x
    have hh : ContinuousAt (fun y : ℝ => logRad (s + y) θ x) 0 :=
      ContinuousAt.log (by fun_prop) (by
        simpa only [add_zero] using norm_ne_zero_iff.mpr hz)
    exact (continuousAt_const.mul hh).continuousWithinAt.tendsto.mono_right (by simp)

private theorem logRad_pair {y : ℝ} (hy : 0 < y) {g : ℝ → ℝ} (hg : Measurable g)
    (hp : Function.Periodic g period) {M : ℝ} (hM : ∀ x, |g x| ≤ M) (θ : ℝ) :
    avg (fun x => g x * logRad y θ x) = avg (fun x => smooth y g x * logRad 0 θ x) := by
  have hleft := logRad_tendsto hy.le hg hM (θ := θ)
  have hright := logRad_tendsto (le_refl 0) (smooth_meas y hg) (smooth_bound hg hM y) (θ := θ)
  simp only [zero_add] at hright
  apply tendsto_nhds_unique hleft
  refine hright.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ))] with t ht
  have hh := smooth_dual hg (logRad_cont ht θ).measurable hp (logRad_periodic t θ)
    hM (logRad_bound ht θ) y
  simpa only [logRad_smooth ht hy, add_comm t y, mul_comm (logRad t θ _)] using hh.symm

-- This centered radial difference of the logarithmic potential has mass 1 / 2.
private noncomputable def logKernel (y θ x : ℝ) : ℝ :=
  (logRad y θ x - logRad 0 θ x + y / 2) / y

private theorem logKernel_int (y θ : ℝ) : Integrable (logKernel y θ) onePeriod :=
  (((logRad_int y θ).sub (logRad_int 0 θ)).add (integrable_const _)).div_const _

private theorem logKernel_mean {y : ℝ} (hy : 0 < y) (θ : ℝ) :
    avg (logKernel y θ) = 1 / 2 := by
  change avg (fun x => (logRad y θ x - logRad 0 θ x + y / 2) / y) = 1 / 2
  rw [show (fun x => (logRad y θ x - logRad 0 θ x + y / 2) / y) =
      (fun x => y⁻¹ * ((logRad y θ - logRad 0 θ) x + y / 2)) by funext x; simp [div_eq_inv_mul]]
  rw [avg_scale, avg_add ((logRad_int y θ).sub (logRad_int 0 θ)) (integrable_const _),
    show avg (logRad y θ - logRad 0 θ) = avg (logRad y θ) - avg (logRad 0 θ) from
      avg_sub (logRad_int y θ) (logRad_int 0 θ), logRad_mean hy.le, logRad_mean le_rfl, avg_const]
  field_simp [hy.ne']
  ring

private theorem logKernel_ae {y : ℝ} (hy : 0 < y) (θ : ℝ) :
    ∀ᵐ x ∂onePeriod, 0 ≤ logKernel y θ x ∧
      logKernel y θ x * ‖phasor x - phasor θ‖ ^ 2 ≤ y / (2 * Real.exp (-y)) := by
  filter_upwards [ae_phasor_ne θ] with x hx
  have hD : 0 < ‖phasor x - phasor θ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hr := Real.exp_pos (-y)
  have he : 1 - Real.exp (-y) ≤ y := by linarith [Real.add_one_le_exp (-y)]
  have he₀ : 0 ≤ 1 - Real.exp (-y) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  unfold logKernel
  rw [logRad_step hx]
  constructor
  · exact div_nonneg (div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) (by norm_num)) hy.le
  · have hh := Real.log_le_sub_one_of_pos
        (show 0 < 1 + (1 - Real.exp (-y)) ^ 2 / (Real.exp (-y) * ‖phasor x - phasor θ‖ ^ 2) by positivity)
    have hle : (1 - Real.exp (-y)) ^ 2 ≤ y ^ 2 := by gcongr
    apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hh (by norm_num : (0 : ℝ) ≤ 2)) hy.le) (sq_nonneg _)).trans
    field_simp [hD.ne', hr.ne', hy.ne']
    nlinarith
private theorem period_close {g : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g period)
    {M : ℝ} (hb : ∀ t, |g t| ≤ M) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 period,
      |g t - g θ| ≤ ε + K * ‖phasor t - phasor θ‖ ^ 2 := by
  let S := Icc 0 period ∩ {t | ε ≤ |g t - g θ|}
  have hS : IsCompact S := isCompact_Icc.inter_right
    (isClosed_le continuous_const (hg.sub continuous_const).abs)
  by_cases hn : S.Nonempty
  · obtain ⟨t, ht, hmin⟩ := hS.exists_isMinOn hn
      ((continuous_phasor.sub continuous_const).norm.continuousOn)
    have hpos : 0 < ‖phasor t - phasor θ‖ := by
      apply norm_pos_iff.mpr
      intro he
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (sub_eq_zero.mp he)
      have hh : t = θ + (k : ℝ) * period := by
        simpa [Complex.mul_im] using congrArg Complex.im hk
      have hgt : g t = g θ := by rw [hh]; exact hp.int_mul k θ
      have h := ht.2
      simp [hgt] at h
      linarith
    have hM : 0 ≤ M := (abs_nonneg _).trans (hb θ)
    refine ⟨(2 * M) / ‖phasor t - phasor θ‖ ^ 2, by positivity, ?_⟩
    intro x hx
    by_cases h : x ∈ S
    · have hD : ‖phasor t - phasor θ‖ ^ 2 ≤ ‖phasor x - phasor θ‖ ^ 2 := by
        gcongr
        exact hmin h
      have hh : |g x - g θ| ≤ 2 * M := by linarith [abs_sub (g x) (g θ), hb x, hb θ]
      have hmul := mul_le_mul_of_nonneg_left hD (show 0 ≤ 2 * M / ‖phasor t - phasor θ‖ ^ 2 by positivity)
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hpos.ne')] at hmul
      linarith
    · have hh : |g x - g θ| < ε := lt_of_not_ge (fun hh => h ⟨hx,hh⟩)
      have : 0 ≤ (2 * M / ‖phasor t - phasor θ‖ ^ 2) * ‖phasor x - phasor θ‖ ^ 2 := by positivity
      linarith
  · refine ⟨0, le_rfl, ?_⟩
    intro t ht
    have hh : ¬ ε ≤ |g t - g θ| := fun h => hn ⟨t, ht, h⟩
    simpa using (lt_of_not_ge hh).le

private theorem abs_avg_le (g : ℝ → ℝ) : |avg g| ≤ avg (fun x => |g x|) := by
  rw [avg_eq, avg_eq, abs_div, abs_of_pos period_pos]
  exact div_le_div_of_nonneg_right abs_integral_le_integral_abs period_pos.le

private theorem logKernel_test {g : ℝ → ℝ} (hg : Continuous g)
    (hp : Function.Periodic g period) {M : ℝ} (hb : ∀ x, |g x| ≤ M) (θ : ℝ) :
    Tendsto (fun y : ℝ => avg (fun x => g x * logKernel y θ x)) (𝓝[>] 0) (𝓝 (g θ / 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK, hclose⟩ := period_close hg hp hb θ (half_pos hε)
  have he : Tendsto (fun y : ℝ => K * (y / (2 * Real.exp (-y)))) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun y : ℝ => K * (y / (2 * Real.exp (-y)))) 0 := by
      fun_prop (disch := norm_num)
    simpa using h.continuousWithinAt.tendsto
  filter_upwards [self_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ)),
    he.eventually (Iio_mem_nhds (half_pos hε))] with y hy hey
  have hk := logKernel_int y θ
  have hk₁ : avg (logKernel y θ) = 1 / 2 := logKernel_mean hy θ
  have h1 := hk.bdd_mul hg.measurable.aestronglyMeasurable (ae_of_all _ hb)
  have h2 := hk.const_mul (g θ)
  have hh : avg (fun x => (g x - g θ) * logKernel y θ x) =
      avg (fun x => g x * logKernel y θ x) - g θ / 2 := by
    simp_rw [sub_mul]
    rw [avg_sub h1 h2, avg_scale, hk₁]
    ring
  rw [Real.dist_eq, ← hh]
  apply (abs_avg_le _).trans_lt
  have h3 := (hk.bdd_mul (hg.sub continuous_const).measurable.aestronglyMeasurable
    (ae_of_all _ fun x => (abs_sub (g x) (g θ)).trans
      (add_le_add (hb x) (hb θ)))).abs
  have hcomp : avg (fun x => |(g x - g θ) * logKernel y θ x|) ≤
      avg (fun x => (ε / 2) * logKernel y θ x + K * (y / (2 * Real.exp (-y)))) := by
    apply avg_mono h3 ((hk.const_mul _).add (integrable_const _))
    filter_upwards [logKernel_ae hy θ, ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx hx'
    change |(g x - g θ) * logKernel y θ x| ≤ _
    rw [abs_mul, abs_of_nonneg hx.1]
    change |g x - g θ| * logKernel y θ x ≤ (ε / 2) * logKernel y θ x + K * (y / (2 * Real.exp (-y)))
    have h := mul_le_mul_of_nonneg_right (hclose x ⟨hx'.1.le,hx'.2⟩) hx.1
    have h' := mul_le_mul_of_nonneg_left hx.2 hK
    nlinarith
  apply hcomp.trans_lt
  rw [avg_add (hk.const_mul _) (integrable_const _), avg_scale, avg_const, hk₁]
  exact (by linarith : ε / 2 * (1 / 2) + K * (y / (2 * Real.exp (-y))) < ε)

private theorem avg_sum_map (s : Multiset ℂ) (F : ℂ → ℝ → ℝ)
    (hF : ∀ w ∈ s, Integrable (F w) onePeriod) :
    Integrable (fun x => (s.map (F · x)).sum) onePeriod ∧
      avg (fun x => (s.map (F · x)).sum) = (s.map (fun w => avg (F w))).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [avg_const]
  | cons a s ih =>
    obtain ⟨hi, he⟩ := ih (fun w hw => hF w (Multiset.mem_cons_of_mem hw))
    have ha := hF a (by simp)
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact ⟨ha.add hi, (avg_add ha hi).trans (by rw [he])⟩

private theorem avg_sum_tendsto (s : Multiset ℂ) (F : ℂ → ℝ → ℝ)
    (a : ℂ → ℝ) (h : ∀ w ∈ s, Tendsto (F w) (𝓝[>] 0) (𝓝 (a w))) :
    Tendsto (fun y => (s.map (F · y)).sum) (𝓝[>] 0) (𝓝 ((s.map a).sum)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (h w (by simp)).add (ih (fun z hz => h z (Multiset.mem_cons_of_mem hz)))

-- Symmetry of the Poisson average moves the radial difference onto the test function.
set_option maxHeartbeats 1000000 in
private theorem avg_root_test (f : ℂ[X]) (hf : 0 < f.natDegree) (h0 : f.coeff 0 ≠ 0)
    {g : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g period)
    {M : ℝ} (hb : ∀ x, |g x| ≤ M)
    (hsm : ∀ y, 0 < y → ∀ x, g x - y ≤ smooth y g x) :
    (f.roots.map (fun w => g w.arg)).sum ≤ f.natDegree * (avg g + 2 * height f) := by
  classical
  let s := f.roots
  let H := Real.log (unitCircleMaximum f / Real.sqrt ‖f.coeff 0 * f.leadingCoeff‖)
  let L := fun x => (s.map (fun w => logRad 0 w.arg x)).sum
  have hiL : Integrable L onePeriod := (avg_sum_map s (fun w => logRad 0 w.arg)
    (fun w _ => logRad_int 0 w.arg)).1
  have hL0 : avg L = 0 := by
    rw [(avg_sum_map s (fun w => logRad 0 w.arg) (fun w _ => logRad_int 0 w.arg)).2]
    simp [logRad_mean le_rfl]
  have hL : ∀ᵐ x ∂onePeriod, L x ≤ H := by
    have hall : ∀ᵐ x ∂onePeriod, ∀ w ∈ s, phasor x ≠ phasor w.arg := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons w s ih =>
        filter_upwards [ae_phasor_ne w.arg, ih] with x h hx
        intro z hz
        rcases Multiset.mem_cons.mp hz with rfl | hz
        · exact h
        · exact hx _ hz
    filter_upwards [hall] with x hx
    have he : L x = Real.log ‖(projected f).eval (phasor x)‖ := by
      rw [projected, eval_multiset_prod, Multiset.map_map]
      simp only [Function.comp_apply, eval_sub, eval_X, eval_C, norm_prod_map]
      rw [Real.log_multiset_prod (fun z hz => by
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
        exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx w hw))), Multiset.map_map]
      simp [L, s, logRad]
    rw [he]
    apply Real.log_le_log
    · rw [projected, eval_multiset_prod, Multiset.map_map, norm_prod_map]
      exact Multiset.prod_pos (fun z hz => by
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
        exact norm_pos_iff.mpr (by simpa using sub_ne_zero.mpr (hx w hw)))
    · exact (projected_bound_boundary f h0 (norm_phasor x)).trans
        (div_le_div_of_nonneg_right (circle_bound f (norm_phasor x).le)
          (Real.sqrt_nonneg _))
  have hs : ∀ y, 0 < y →
      (s.map (fun w => avg (fun x => g x * logKernel y w.arg x))).sum ≤
        (s.card : ℝ) * avg g / 2 + H := by
    intro y hy
    let j := smooth y g
    have hj : Measurable j := smooth_meas y hg.measurable
    have hjb : ∀ x, |j x| ≤ M := smooth_bound hg.measurable hb y
    have hD : ∀ x, |j x - g x| ≤ M + M := fun x => (abs_sub _ _).trans (add_le_add (hjb x) (hb x))
    have hiD := int_bounded (hj.sub hg.measurable) hD
    have hDj : avg (fun x => j x - g x) = 0 := by
      rw [avg_sub (int_bounded hj hjb) (int_continuous hg), smooth_mean hg.measurable hp hb, sub_self]
    have hpair (w : ℂ) : avg (fun x => g x * logKernel y w.arg x) =
        avg (fun x => (j x - g x) * logRad 0 w.arg x) / y + avg g / 2 := by
      have h (t : ℝ) := (logRad_int t w.arg).bdd_mul hg.measurable.aestronglyMeasurable (ae_of_all _ hb)
      have h' := (logRad_int 0 w.arg).bdd_mul hj.aestronglyMeasurable (ae_of_all _ hjb)
      rw [show (fun x => g x * logKernel y w.arg x) =
        (fun x => y⁻¹ * ((g x * logRad y w.arg x - g x * logRad 0 w.arg x) + (y / 2) * g x)) by
          funext x; unfold logKernel; simp only [div_eq_mul_inv]; ring]
      have hsum := avg_add
        (f := fun x => g x * logRad y w.arg x - g x * logRad 0 w.arg x)
        (g := fun x => (y / 2) * g x) ((h y).sub (h 0)) ((int_continuous hg).const_mul _)
      rw [avg_scale, hsum, avg_sub (h y) (h 0), avg_scale, logRad_pair hy hg.measurable hp hb]
      simp_rw [sub_mul]
      rw [avg_sub h' (h 0)]
      field_simp [hy.ne']
      ring
    simp_rw [hpair]
    rw [Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
    simp_rw [div_eq_mul_inv, Multiset.sum_map_mul_right]
    rw [← (avg_sum_map s (fun w x => (j x - g x) * logRad 0 w.arg x)
      (fun w _ => (logRad_int 0 w.arg).bdd_mul (hj.sub hg.measurable).aestronglyMeasurable
        (ae_of_all _ hD))).2]
    have hx : avg (fun x => (j x - g x) * L x) ≤ y * H := by
      have hF : Integrable (fun x => (j x - g x) * L x) onePeriod :=
        hiL.bdd_mul (hj.sub hg.measurable).aestronglyMeasurable (ae_of_all _ hD)
      have hiH : Integrable (fun x => H - L x) onePeriod := (integrable_const H).sub hiL
      have hGL : Integrable (fun x => (g x - j x) * (H - L x)) onePeriod :=
        hiH.bdd_mul (hg.measurable.sub hj).aestronglyMeasurable (ae_of_all _ fun x => by
          change |g x - j x| ≤ M + M
          rw [abs_sub_comm]
          exact hD x)
      have hHY : Integrable (fun x => y * (H - L x)) onePeriod := hiH.const_mul y
      have htmp : avg (fun x => (g x - j x) * (H - L x)) ≤ y * H := by
        calc
          _ ≤ avg (fun x => y * (H - L x)) := by
            apply avg_mono hGL hHY
            filter_upwards [hL] with x hx
            exact mul_le_mul_of_nonneg_right (by linarith [hsm y hy x]) (sub_nonneg.mpr hx)
          _ = _ := by
            rw [avg_scale, avg_sub (f := fun _ => H) (integrable_const H) hiL, avg_const, hL0, sub_zero]
      have he' : (fun x => (g x - j x) * (H - L x)) =
          fun x => (j x - g x) * L x - H * (j x - g x) := by funext x; ring
      rw [he', avg_sub hF (g := fun x => H * (j x - g x)) (hiD.const_mul H),
        avg_scale, hDj, mul_zero, sub_zero] at htmp
      exact htmp
    have he : (fun x => (s.map (fun w => (j x - g x) * logRad 0 w.arg x)).sum) =
        fun x => (j x - g x) * L x := by
      funext x
      exact Multiset.sum_map_mul_left (s := s) (f := fun w => logRad 0 w.arg x) (a := j x - g x)
    rw [he]
    have hx' : avg (fun x => (j x - g x) * L x) / y ≤ H := (div_le_iff₀ hy).2 (by linarith)
    simpa only [div_eq_mul_inv, mul_assoc, add_comm H] using
      add_le_add_left hx' ((s.card : ℝ) * (avg g * 2⁻¹))
  have hlim := avg_sum_tendsto s _ _ (fun w _ => logKernel_test hg hp hb w.arg)
  have he : (s.map (fun w => g w.arg / 2)).sum ≤ (s.card : ℝ) * avg g / 2 + H :=
    le_of_tendsto hlim ((show ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y from self_mem_nhdsWithin).mono hs)
  simp_rw [div_eq_mul_inv, Multiset.sum_map_mul_right] at he
  have hn := (IsAlgClosed.splits f).natDegree_eq_card_roots
  have h' : (s.card : ℝ) * (2 * height f) = 2 * H := by
    rw [height, show s.card = f.natDegree from hn.symm]
    field_simp [Nat.cast_ne_zero.mpr hf.ne']
    simp [H]
  change (s.map (fun w => g w.arg)).sum ≤ _
  calc
    _ ≤ (s.card : ℝ) * avg g + 2 * H := by linarith [he]
    _ = _ := by rw [← h', mul_add, show s.card = f.natDegree from hn.symm]

private theorem height_nonneg (f : ℂ[X]) (h0 : f.coeff 0 ≠ 0) : 0 ≤ height f := by
  have he : ‖(projected f).eval 0‖ = 1 := by
    rw [projected, eval_multiset_prod, Multiset.map_map, norm_prod_map]
    simp
  have h := projected_bound f h0 (z := 0) (by simp)
  rw [he] at h
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem test_count (f : ℂ[X]) {a b R : ℝ} (hR : 0 < R) :
    (arcRootCount f a b : ℝ) * R ≤ (f.roots.map (fun w => arcMajorant (a * period) (b * period) R w.arg)).sum := by
  classical
  have h (w : ℂ) (hw : angleInArc a b w) :
      arcMajorant (a * period) (b * period) R w.arg = R := by
    apply arcMajorant_of_mem hR.le
    obtain ⟨k, ha, hb⟩ := hw
    refine mem_periodicArc.mpr ⟨k, ?_⟩
    constructor
    · have h := mul_le_mul_of_nonneg_right ha period_pos.le
      rwa [add_mul, div_mul_cancel₀ _ period_pos.ne'] at h
    · have h := mul_le_mul_of_nonneg_right hb period_pos.le
      rwa [add_mul, div_mul_cancel₀ _ period_pos.ne'] at h
  unfold arcRootCount
  induction f.roots using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    by_cases hw : angleInArc a b w
    · simp only [Multiset.filter_cons_of_pos s hw, Multiset.card_cons, Nat.cast_add, Nat.cast_one,
        Multiset.map_cons, Multiset.sum_cons, h w hw, add_mul, one_mul]
      linarith
    · simp only [Multiset.filter_cons_of_neg s hw, Multiset.map_cons, Multiset.sum_cons]
      exact ih.trans (le_add_of_nonneg_left (show 0 ≤ arcMajorant _ _ _ _ from Real.sqrt_nonneg _))

private theorem sharp_upper (f : ℂ[X]) (hf : 0 < f.natDegree) (h0 : f.coeff 0 ≠ 0) :
    angularDiscrepancy f ≤ Real.sqrt 2 * Real.sqrt (height f) := by
  have hH := height_nonneg f h0
  have hn : (0 : ℝ) < f.natDegree := by exact_mod_cast hf
  unfold angularDiscrepancy
  refine csSup_le ?_ ?_
  · refine ⟨(arcRootCount f 0 0 : ℝ) / f.natDegree, 0, 0, le_rfl, by norm_num, by simp⟩
  rintro _ ⟨a, b, hab, hba, rfl⟩
  let d := (arcRootCount f a b : ℝ) / f.natDegree - (b - a)
  change d ≤ _
  by_cases hd : d ≤ 0
  · exact hd.trans (by positivity)
  have hd' : 0 < d := lt_of_not_ge hd
  let R := 2 * d
  have hR : 0 < R := by positivity
  let A := a * period
  let B := b * period
  have hab' : A ≤ B := mul_le_mul_of_nonneg_right hab period_pos.le
  have hba' : B < A + period := by
    simpa [A, B, add_mul] using mul_lt_mul_of_pos_right hba period_pos
  have ht := avg_root_test f hf h0 (arcMajorant_cont A B R) (arcMajorant_periodic A B R)
    (M := R) (fun x => by
      change |bump R _| ≤ R
      rw [abs_of_nonneg (show 0 ≤ bump R _ from Real.sqrt_nonneg _)]
      exact bump_le hR.le _) (fun y hy x => arcMajorant_smooth hab' hR hy x)
  have hc := (test_count f (a := a) (b := b) hR).trans ht
  have hi := arcMajorant_integral hab' hba' hR
  have hlen : (B - A) / period = b - a := by dsimp [A,B]; rw [← sub_mul, mul_div_cancel_right₀ _ period_pos.ne']
  rw [hlen] at hi
  have he := (div_le_iff₀ hn).2 (show (arcRootCount f a b : ℝ) * R ≤
      (R * (b - a) + R ^ 2 / 4 + 2 * height f) * (f.natDegree : ℝ) from
    hc.trans (by rw [mul_comm]; gcongr))
  have he' : R * d ≤ R ^ 2 / 4 + 2 * height f := by
    dsimp [d]
    rw [mul_sub]
    rw [show (arcRootCount f a b : ℝ) * R / f.natDegree =
      R * ((arcRootCount f a b : ℝ) / f.natDegree) by ring] at he
    linarith
  have hdsq : d ^ 2 ≤ 2 * height f := by dsimp [R] at he'; nlinarith
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  rwa [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hH]

open Finset
open scoped fwdDiff

private noncomputable def coefficientPair (h : ℝ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  lsum (fun j => h j • LinearMap.id)

private theorem coefficientPair_monomial (h : ℝ → ℝ) (j : ℕ) (c : ℝ) :
    coefficientPair h (monomial j c) = c * h j := by
  simp [coefficientPair, sum_monomial_index, mul_comm]

private theorem coefficientPair_difference (h : ℝ → ℝ) (p : ℝ[X]) :
    coefficientPair h ((X - 1) * p) = coefficientPair (Δ_[1] h) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [mul_add, hp, hq]
  | monomial j c =>
    rw [sub_mul, one_mul, X_mul_monomial, map_sub, coefficientPair_monomial,
      coefficientPair_monomial, coefficientPair_monomial]
    simp [fwdDiff, mul_sub]

private theorem coefficientPair_power (h : ℝ → ℝ) (r : ℕ) (p : ℝ[X]) :
    coefficientPair h ((X - 1) ^ r * p) = coefficientPair ((Δ_[1])^[r] h) p := by
  induction r generalizing h with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_assoc, coefficientPair_difference, ih, Function.iterate_succ_apply]

private theorem backward_difference (f : ℝ → ℝ) (r : ℕ) (x : ℝ) :
    (Δ_[-1])^[r] f x = (-1 : ℝ) ^ r * ((Δ_[1])^[r] f) (x - r) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff, ih, ih]
    simp only [fwdDiff, Nat.cast_succ, pow_succ]
    rw [show x + (-1 : ℝ) - r = x - (r + 1) by ring, show x - (r + 1) + 1 = x - r by ring]
    ring

private theorem twice_differences (q : ℝ[X]) (r : ℕ) (hq : q.natDegree < r + r) :
    (Δ_[1])^[r] ((Δ_[-1])^[r] q.eval) = 0 := by
  have he : (Δ_[-1])^[r] q.eval =
      ((-1 : ℝ) ^ r) • (fun x : ℝ => (Δ_[1])^[r] q.eval (x + (-(r : ℝ)))) := by
    funext x
    simpa [sub_eq_add_neg] using backward_difference q.eval r x
  rw [he, fwdDiff_iter_const_smul]
  funext x
  change (-1 : ℝ) ^ r * ((Δ_[1])^[r] (fun v => (Δ_[1])^[r] q.eval (v + (-(r : ℝ)))) x) = 0
  rw [fwdDiff_iter_comp_add, ← Function.iterate_add_apply,
    q.fwdDiff_iter_eq_zero_of_degree_lt hq, Pi.zero_apply, mul_zero]

-- The auxiliary polynomial vanishes at -r, …, -1 and m + 1, …, m + r - 1, where r = k + 1.
private noncomputable def sharpAux (m k : ℕ) : ℝ[X] :=
  (∏ i ∈ range (k + 1), (X + C ((i : ℝ) + 1))) *
  (∏ i ∈ range k, (C ((m : ℝ) + i + 1) - X))

private theorem sharpAux_eval (m k : ℕ) (x : ℝ) :
    (sharpAux m k).eval x =
      (∏ i ∈ range (k + 1), (x + i + 1)) * (∏ i ∈ range k, ((m : ℝ) + i + 1 - x)) := by
  rw [sharpAux, eval_mul]
  congr 1
  · rw [← coe_evalRingHom, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    change (X + C ((i : ℝ) + 1)).eval x = _
    simp [add_assoc]
  · rw [← coe_evalRingHom, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    change (C ((m : ℝ) + i + 1) - X).eval x = _
    simp

private theorem sharpAux_degree (m k : ℕ) : (sharpAux m k).natDegree < k + 1 + (k + 1) := by
  have h₁ : (∏ i ∈ range (k + 1), (X + C ((i : ℝ) + 1))).natDegree ≤ k + 1 := by
    apply (natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ range (k + 1), 1 := Finset.sum_le_sum (fun i _ =>
        (natDegree_add_le _ _).trans (by rw [natDegree_X, natDegree_C]; decide))
      _ = _ := by simp
  have h₂ : (∏ i ∈ range k, (C ((m : ℝ) + i + 1) - X)).natDegree ≤ k := by
    apply (natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ range k, 1 := Finset.sum_le_sum (fun i _ =>
        (natDegree_sub_le _ _).trans (by rw [natDegree_X, natDegree_C]; decide))
      _ = _ := by simp
  exact (natDegree_mul_le.trans (add_le_add h₁ h₂)).trans_lt (by omega)

private theorem sharpAux_left {m k : ℕ} (j i : ℕ) (hji : j < i) (hi : i ≤ k + 1) :
    (sharpAux m k).eval ((j : ℝ) - i) = 0 := by
  rw [sharpAux_eval]
  apply mul_eq_zero_of_left
  apply Finset.prod_eq_zero (i := i - j - 1) (by simp; omega)
  have he : i - j - 1 + 1 + j = i := by omega
  have he' := congrArg (fun n : ℕ => (n : ℝ)) he
  push_cast at he'
  linarith

private theorem sharpAux_right {m k u : ℕ} (hm : m < u) (hu : u < m + k + 1) :
    (sharpAux m k).eval (u : ℝ) = 0 := by
  rw [sharpAux_eval]
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (i := u - m - 1) (by simp; omega)
  have he : m + (u - m - 1) + 1 = u := by omega
  exact_mod_cast (show ((m : ℝ) + (u - m - 1 : ℕ) + 1 - (u : ℝ)) = 0 by
    have hh := congrArg (fun n : ℕ => (n : ℝ)) he
    push_cast at hh
    linarith)

private noncomputable def coefficientPolynomial (m : ℕ) (q : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ range (m + 1), monomial j (q.eval (j : ℝ))

private theorem coefficientPolynomial_coeff (m j : ℕ) (q : ℝ[X]) :
    (coefficientPolynomial m q).coeff j = if j ≤ m then q.eval (j : ℝ) else 0 := by
  classical
  simp [coefficientPolynomial, coeff_monomial, eq_comm]

private theorem coeff_root_power (Q : ℝ[X]) (r j : ℕ) :
    (((X - 1) ^ r) * Q).coeff j =
      ∑ i ∈ range (r + 1), (-1 : ℝ) ^ (r - i) * (r.choose i) *
        (if i ≤ j then Q.coeff (j - i) else 0) := by
  rw [sub_eq_add_neg, add_pow, Finset.sum_mul, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← C_1, ← map_neg, ← map_pow, ← C_eq_natCast]
  rw [show X ^ i * C ((-1 : ℝ) ^ (r - i)) * C (r.choose i : ℝ) * Q =
      (X ^ i * Q) * C ((-1 : ℝ) ^ (r - i)) * C (r.choose i : ℝ) by ring,
      coeff_mul_C, coeff_mul_C, coeff_X_pow_mul']
  ring

private noncomputable def sharpRealPolynomial (m k : ℕ) : ℝ[X] :=
  (X - 1) ^ (k + 1) * coefficientPolynomial m (sharpAux m k)

private theorem sharpReal_coeff {m k j : ℕ} (hj : j ≤ m + k + 1) :
    (Δ_[-1])^[k + 1] (sharpAux m k).eval (j : ℝ) =
      (sharpRealPolynomial m k).coeff j +
        (if j = m + k + 1 then (-1 : ℝ) ^ (k + 1) * (sharpAux m k).eval (j : ℝ) else 0) := by
  classical
  rw [fwdDiff_iter_eq_sum_shift, sharpRealPolynomial, coeff_root_power]
  have hterm (i : ℕ) (hi : i ∈ range (k + 1 + 1)) :
      ((-1 : ℤ) ^ (k + 1 - i) * (k + 1).choose i) • (sharpAux m k).eval ((j : ℝ) + i • (-1 : ℝ)) =
        (-1 : ℝ) ^ (k + 1 - i) * (k + 1).choose i *
          (if i ≤ j then (coefficientPolynomial m (sharpAux m k)).coeff (j - i) else 0) +
        (if j = m + k + 1 ∧ i = 0 then (-1 : ℝ) ^ (k + 1) * (sharpAux m k).eval (j : ℝ) else 0) := by
    rw [zsmul_eq_mul]
    push_cast
    simp only [nsmul_eq_mul, mul_neg, mul_one, ← sub_eq_add_neg]
    by_cases hij : i ≤ j
    · rw [if_pos hij, coefficientPolynomial_coeff, ← Nat.cast_sub hij]
      by_cases h : j - i ≤ m
      · rw [if_pos h, if_neg (by omega), add_zero]
      · rw [if_neg h, mul_zero, zero_add]
        by_cases he : j = m + k + 1 ∧ i = 0
        · rcases he with ⟨rfl,rfl⟩
          simp
        · rw [if_neg he, sharpAux_right (by omega) (by omega), mul_zero]
    · rw [if_neg hij, mul_zero, zero_add, if_neg (by omega),
        sharpAux_left j i (by omega) (by simp at hi; omega), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  by_cases hj' : j = m + k + 1
  · simp [hj', Finset.sum_ite_eq']
  · simp [hj']

private theorem sharpAux_positive (m k : ℕ) :
    0 < (sharpAux m k).eval (m : ℝ) ∧ 0 < (sharpAux m k).eval 0 := by
  rw [sharpAux_eval, sharpAux_eval]
  constructor
  · exact mul_pos (Finset.prod_pos (fun i _ => by positivity))
      (Finset.prod_pos (fun i _ => by linarith [Nat.cast_nonneg (α := ℝ) i]))
  · exact mul_pos (Finset.prod_pos (fun i _ => by positivity))
      (Finset.prod_pos (fun i _ => by linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) m]))

private theorem sharpReal_degree (m k : ℕ) : (sharpRealPolynomial m k).natDegree = m + k + 1 := by
  have hd : (coefficientPolynomial m (sharpAux m k)).natDegree = m := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => by rw [coefficientPolynomial_coeff, if_neg (by omega)])
    · rw [coefficientPolynomial_coeff, if_pos le_rfl]
      exact (sharpAux_positive m k).1.ne'
  have hn : coefficientPolynomial m (sharpAux m k) ≠ 0 := by
    intro he
    have hx := congrArg (fun p : ℝ[X] => p.coeff m) he
    change (coefficientPolynomial m (sharpAux m k)).coeff m = 0 at hx
    rw [coefficientPolynomial_coeff, if_pos le_rfl] at hx
    exact (sharpAux_positive m k).1.ne' hx
  have hX : (X - 1 : ℝ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℝ)
  have hD : (X - 1 : ℝ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℝ)
  rw [sharpRealPolynomial, natDegree_mul (pow_ne_zero _ hX) hn, hd, natDegree_pow, hD]
  omega

private theorem sharpReal_leadingCoeff (m k : ℕ) :
    (sharpRealPolynomial m k).leadingCoeff = (sharpAux m k).eval (m : ℝ) := by
  rw [sharpRealPolynomial, leadingCoeff_mul, leadingCoeff_pow]
  have hl : (X - 1 : ℝ[X]).leadingCoeff = 1 := by simpa using leadingCoeff_X_sub_C (1 : ℝ)
  rw [hl, one_pow, one_mul]
  unfold leadingCoeff
  rw [show (coefficientPolynomial m (sharpAux m k)).natDegree = m by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => by rw [coefficientPolynomial_coeff, if_neg (by omega)])
    · rw [coefficientPolynomial_coeff, if_pos le_rfl]
      exact (sharpAux_positive m k).1.ne', coefficientPolynomial_coeff, if_pos le_rfl]

private theorem sharpReal_const (m k : ℕ) :
    (sharpRealPolynomial m k).coeff 0 = (-1 : ℝ) ^ (k + 1) * (sharpAux m k).eval 0 := by
  rw [sharpRealPolynomial, coeff_zero_eq_eval_zero, eval_mul, eval_pow, eval_sub,
    eval_X, eval_one, zero_sub, ← coeff_zero_eq_eval_zero, coefficientPolynomial_coeff]
  simp

private theorem coefficientPair_range (p : ℝ[X]) (h : ℝ → ℝ) {n : ℕ} (hn : p.natDegree ≤ n) :
    coefficientPair h p = ∑ j ∈ range (n + 1), p.coeff j * h j := by
  classical
  rw [coefficientPair, lsum_apply, Polynomial.sum_def]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_comm (h _)]
  apply Finset.sum_subset
  · intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp j hj).trans hn))
  · intro j _ hj
    simp [notMem_support_iff.mp hj]

-- The backward difference agrees with the coefficients below the leading degree.
-- Pairing it with the coefficient vector gives zero by taking r more differences.
private theorem sharpReal_sq (m k : ℕ) :
    let p := sharpRealPolynomial m k
    let n := m + k + 1
    (∑ j ∈ range (n + 1), p.coeff j ^ 2) =
      -(p.leadingCoeff * ((-1 : ℝ) ^ (k + 1) * (sharpAux m k).eval (n : ℝ))) := by
  classical
  dsimp only
  let p := sharpRealPolynomial m k
  let n := m + k + 1
  let w := (Δ_[-1])^[k + 1] (sharpAux m k).eval
  have hd : p.natDegree = n := sharpReal_degree m k
  have hp : coefficientPair w p = 0 := by
    change coefficientPair w ((X - 1) ^ (k + 1) * coefficientPolynomial m (sharpAux m k)) = 0
    rw [coefficientPair_power, twice_differences _ _ (sharpAux_degree m k)]
    simp [coefficientPair, Polynomial.sum_def]
  rw [coefficientPair_range p w hd.le] at hp
  have he (j : ℕ) (hj : j ∈ range (n + 1)) :
      p.coeff j * w j = p.coeff j ^ 2 +
        if j = n then p.leadingCoeff * ((-1 : ℝ) ^ (k + 1) * (sharpAux m k).eval (n : ℝ)) else 0 := by
    have hw : w j = p.coeff j +
        (if j = n then (-1 : ℝ) ^ (k + 1) * (sharpAux m k).eval (j : ℝ) else 0) :=
      sharpReal_coeff (m := m) (k := k) (Finset.mem_range_succ_iff.mp hj)
    rw [hw]
    by_cases h : j = n
    · subst j
      have hpn : p.coeff n = p.leadingCoeff := by rw [← hd, leadingCoeff]
      simp [hpn]
      ring
    · simp [if_neg h]
      ring
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib] at hp
  simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, if_true] at hp
  change (∑ j ∈ range (n + 1), p.coeff j ^ 2) = _
  linarith

private noncomputable def sharpProduct (m k : ℕ) : ℝ :=
  ∏ i ∈ range (k + 1), (((m : ℝ) + k + 1 + i + 1) / ((m : ℝ) + i + 1))

private theorem sharpAux_ratio_ends (m k : ℕ) :
    (sharpAux m k).eval 0 = (sharpAux m k).eval (m : ℝ) * ((k : ℝ) + 1) / ((m : ℝ) + k + 1) := by
  rw [sharpAux_eval, sharpAux_eval]
  simp only [zero_add, sub_zero, Finset.prod_range_succ]
  have he (i : ℕ) : (m : ℝ) + i + 1 - m = i + 1 := by ring
  simp only [he]
  field_simp

private theorem sharpAux_far (m k : ℕ) :
    -((-1 : ℝ) ^ (k + 1) * (sharpAux m k).eval ((m + k + 1 : ℕ) : ℝ)) =
      (sharpAux m k).eval (m : ℝ) * sharpProduct m k := by
  rw [sharpAux_eval, sharpAux_eval, sharpProduct]
  push_cast
  have he (i : ℕ) : ((m : ℝ) + i + 1 - ((m : ℝ) + k + 1)) = -(k - i) := by ring
  have hf (i : ℕ) : (m : ℝ) + i + 1 - m = i + 1 := by ring
  simp only [he, hf, Finset.prod_neg, Finset.card_range, Finset.prod_div_distrib]
  have hr : (∏ i ∈ range k, ((k : ℝ) - i)) = ∏ i ∈ range k, ((i : ℝ) + 1) := by
    rw [← Finset.prod_range_reflect (fun i : ℕ => (i : ℝ) + 1) k]
    apply Finset.prod_congr rfl
    intro i hi
    have hh : k - 1 - i + 1 + i = k := by simp at hi; omega
    exact (by have hc := congrArg (fun n : ℕ => (n : ℝ)) hh; push_cast at hc; linarith)
  rw [hr, pow_succ]
  let A := ∏ x ∈ range (k + 1), ((m : ℝ) + k + 1 + x + 1)
  let B := ∏ i ∈ range (k + 1), ((m : ℝ) + i + 1)
  let D := ∏ i ∈ range k, ((i : ℝ) + 1)
  change - ((-1 : ℝ) ^ k * (-1) * (A * ((-1 : ℝ) ^ k * D))) = (B * D) * (A / B)
  rw [show - ((-1 : ℝ) ^ k * (-1) * (A * ((-1 : ℝ) ^ k * D))) =
    (((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k)) * (A * D) by ring, ← mul_pow]
  norm_num
  have hp : (∏ i ∈ range (k + 1), ((m : ℝ) + i + 1)) ≠ 0 :=
    (Finset.prod_pos (fun i _ => by positivity)).ne'
  field_simp [show B ≠ 0 from hp]

private theorem sharpProduct_pos (m k : ℕ) : 0 < sharpProduct m k :=
  Finset.prod_pos fun i _ => by positivity

private theorem sharpProduct_log (m k : ℕ) :
    Real.log (sharpProduct m k) ≤ ((k : ℝ) + 1) ^ 2 / ((m : ℝ) + 1) := by
  rw [sharpProduct, Real.log_prod (fun i _ => by positivity)]
  calc
    _ ≤ ∑ _i ∈ range (k + 1), ((k : ℝ) + 1) / ((m : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro i hi
      have hden : 0 < (m : ℝ) + i + 1 := by positivity
      have hratio : ((m : ℝ) + k + 1 + i + 1) / ((m : ℝ) + i + 1) - 1 =
          ((k : ℝ) + 1) / ((m : ℝ) + i + 1) := by field_simp; ring
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [hratio]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i])
    _ = _ := by simp [nsmul_eq_mul]; ring

private noncomputable def sharpPolynomial (m k : ℕ) : ℂ[X] :=
  (sharpRealPolynomial m k).map Complex.ofRealHom

private theorem sharpPolynomial_degree (m k : ℕ) : (sharpPolynomial m k).natDegree = m + k + 1 :=
  (natDegree_map_eq_of_injective Complex.ofReal_injective _).trans (sharpReal_degree _ _)

private theorem sharpPolynomial_leading (m k : ℕ) :
    (sharpPolynomial m k).leadingCoeff = Complex.ofReal ((sharpAux m k).eval (m : ℝ)) := by
  rw [sharpPolynomial, leadingCoeff_map_of_injective Complex.ofReal_injective, sharpReal_leadingCoeff]
  rfl

private theorem sharpPolynomial_const (m k : ℕ) :
    (sharpPolynomial m k).coeff 0 = (((-1 : ℝ) ^ (k + 1) * (sharpAux m k).eval 0 : ℝ) : ℂ) := by
  simp only [sharpPolynomial, coeff_map, sharpReal_const]
  rfl

private theorem sharpPolynomial_const_ne (m k : ℕ) : (sharpPolynomial m k).coeff 0 ≠ 0 := by
  rw [sharpPolynomial_const]
  exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) (sharpAux_positive _ _).2.ne')

private theorem sharpPolynomial_norm_sq (m k : ℕ) :
    ∑ i ∈ range (m + k + 1 + 1), ‖(sharpPolynomial m k).coeff i‖ ^ 2 =
      (sharpAux m k).eval (m : ℝ) ^ 2 * sharpProduct m k := by
  have hl := sharpReal_sq m k
  dsimp only at hl
  rw [sharpReal_leadingCoeff] at hl
  have he := sharpAux_far m k
  simp only [sharpPolynomial, coeff_map]
  change (∑ i ∈ range (m + k + 1 + 1), ‖(↑((sharpRealPolynomial m k).coeff i) : ℂ)‖ ^ 2) = _
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hl]
  linear_combination ((sharpAux m k).eval (m : ℝ)) * he

private theorem sharpPolynomial_norm_const (m k : ℕ) :
    ‖(sharpPolynomial m k).coeff 0 * (sharpPolynomial m k).leadingCoeff‖ =
      (sharpAux m k).eval (m : ℝ) ^ 2 * (((k : ℝ) + 1) / ((m : ℝ) + k + 1)) := by
  rw [sharpPolynomial_const, sharpPolynomial_leading, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (sharpAux_positive _ _).2, abs_of_pos (sharpAux_positive _ _).1,
    sharpAux_ratio_ends]
  ring

private theorem circleMaximum_sq (p : ℂ[X]) :
    unitCircleMaximum p ^ 2 ≤ ((p.natDegree : ℝ) + 1) *
      ∑ i ∈ range (p.natDegree + 1), ‖p.coeff i‖ ^ 2 := by
  let S := ∑ i ∈ range (p.natDegree + 1), ‖p.coeff i‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hM : unitCircleMaximum p ≤ S := by
    unfold unitCircleMaximum
    refine csSup_le ?_ ?_
    · exact ⟨‖p.eval 1‖, 1, norm_one, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [p.eval_eq_sum_range]
      exact (norm_sum_le _ _).trans_eq (by simp [S, norm_pow, hz])
  have hM₀ : 0 ≤ unitCircleMaximum p :=
    (norm_nonneg (p.eval 0)).trans (circle_bound p (z := 0) (by simp))
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (range (p.natDegree + 1))
    (fun _ => (1 : ℝ)) (fun i => ‖p.coeff i‖)
  exact (by gcongr : unitCircleMaximum p ^ 2 ≤ S ^ 2).trans (by simpa [S] using hs)

private theorem sharpPolynomial_discrepancy (m k : ℕ) :
    ((k : ℝ) + 1) / ((m : ℝ) + k + 1) ≤ angularDiscrepancy (sharpPolynomial m k) := by
  classical
  let p := sharpPolynomial m k
  have hd : p.natDegree = m + k + 1 := sharpPolynomial_degree m k
  have hdeg : 0 < p.natDegree := by rw [hd]; omega
  have hp : p ≠ 0 := by
    have h0 : p.coeff 0 ≠ 0 := sharpPolynomial_const_ne m k
    intro h
    exact h0 (by simp [h])
  have hroot : (X - C (1 : ℂ)) ^ (k + 1) ∣ p := by
    have hh : (X - 1 : ℝ[X]) ^ (k + 1) ∣ sharpRealPolynomial m k := dvd_mul_right _ _
    simpa [p, sharpPolynomial] using map_dvd (mapRingHom Complex.ofRealHom) hh
  have hmult : k + 1 ≤ rootMultiplicity 1 p := (le_rootMultiplicity_iff hp).2 hroot
  have hang : angleInArc 0 0 (1 : ℂ) := ⟨0, by simp [Complex.arg_one]⟩
  have hcard : k + 1 ≤ arcRootCount p 0 0 := by
    unfold arcRootCount
    have h := Multiset.count_le_card (1 : ℂ) (p.roots.filter (angleInArc 0 0))
    rw [Multiset.count_filter, if_pos hang, count_roots] at h
    exact hmult.trans h
  have h := arc_le_discrepancy p hdeg (a := 0) (b := 0) le_rfl (by norm_num)
  rw [sub_self, sub_zero, hd] at h
  push_cast at h
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)).trans h

private theorem sharpPolynomial_height (m k : ℕ) :
    height (sharpPolynomial m k) ≤
      Real.log ((m : ℝ) + k + 1 + 1) / ((m : ℝ) + k + 1) +
        ((k : ℝ) + 1) ^ 2 / (2 * ((m : ℝ) + k + 1) * ((m : ℝ) + 1)) := by
  let p := sharpPolynomial m k
  let n : ℝ := (m : ℝ) + k + 1
  let r : ℝ := (k : ℝ) + 1
  let a := (sharpAux m k).eval (m : ℝ)
  let M := unitCircleMaximum p
  let D := ‖p.coeff 0 * p.leadingCoeff‖
  let V := sharpProduct m k
  have hn : 0 < n := by dsimp [n]; positivity
  have hr : 1 ≤ r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have ha : 0 < a := (sharpAux_positive _ _).1
  have hV : 0 < V := sharpProduct_pos _ _
  have hM : 0 < M := by
    have hz : 0 < ‖p.eval 0‖ := by
      simpa only [← coeff_zero_eq_eval_zero, norm_pos_iff] using sharpPolynomial_const_ne m k
    exact hz.trans_le (circle_bound p (z := 0) (by simp))
  have hnd : (p.natDegree : ℝ) = n := by
    rw [show p.natDegree = m + k + 1 from sharpPolynomial_degree m k]
    push_cast
    rfl
  have hD : D = a ^ 2 * (r / n) := sharpPolynomial_norm_const m k
  have hD₀ : 0 < D := hD ▸ (by positivity)
  have hnorm : M ^ 2 ≤ (n + 1) * (a ^ 2 * V) := by
    have h := circleMaximum_sq p
    rw [hnd, show p.natDegree = m + k + 1 from sharpPolynomial_degree m k,
      sharpPolynomial_norm_sq] at h
    exact h
  have hratio : (M / Real.sqrt D) ^ 2 ≤ (n + 1) ^ 2 * V := by
    rw [div_pow, Real.sq_sqrt hD₀.le]
    apply (div_le_iff₀ hD₀).2
    have hnr : n ≤ (n + 1) * r := by nlinarith [mul_nonneg (show 0 ≤ n + 1 by positivity) (sub_nonneg.mpr hr)]
    have hnr' : 1 ≤ (n + 1) * (r / n) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ hn).2 (by simpa using hnr)
    calc
      _ ≤ (n + 1) * (a ^ 2 * V) * 1 := by simpa using hnorm
      _ ≤ (n + 1) * (a ^ 2 * V) * ((n + 1) * (r / n)) :=
        mul_le_mul_of_nonneg_left hnr' (by positivity)
      _ = _ := by rw [hD]; ring
  have hlog := Real.log_le_log (show 0 < (M / Real.sqrt D) ^ 2 by positivity) hratio
  rw [Real.log_pow, Real.log_mul (by positivity) hV.ne', Real.log_pow] at hlog
  have hVlog : Real.log V ≤ r ^ 2 / ((m : ℝ) + 1) := sharpProduct_log _ _
  change Real.log (M / Real.sqrt D) / (p.natDegree : ℝ) ≤
    Real.log (n + 1) / n + r ^ 2 / (2 * n * ((m : ℝ) + 1))
  rw [hnd]
  have hsum : Real.log (M / Real.sqrt D) ≤ Real.log (n + 1) + r ^ 2 / (2 * ((m : ℝ) + 1)) := by
    rw [mul_comm (2 : ℝ), ← div_div]
    norm_num at hlog
    linarith
  calc
    _ ≤ (Real.log (n + 1) + r ^ 2 / (2 * ((m : ℝ) + 1))) / n :=
      div_le_div_of_nonneg_right hsum hn.le
    _ = _ := by rw [add_div, div_div, mul_right_comm (2 : ℝ)]

-- Take m = A * r and let r grow for each fixed A, then let A grow.
private theorem sharp_lower (C : ℝ)
    (hC : ∀ f : ℂ[X], 0 < f.natDegree → f.coeff 0 ≠ 0 →
      angularDiscrepancy f ≤ C * Real.sqrt (height f)) : Real.sqrt 2 ≤ C := by
  have hc : 0 < C := by
    let p := sharpPolynomial 0 0
    have h := sharpPolynomial_discrepancy 0 0
    norm_num at h
    have hd : 0 < p.natDegree := by rw [sharpPolynomial_degree]; decide
    have hpos := (zero_lt_one.trans_le h).trans_le (hC p hd (sharpPolynomial_const_ne _ _))
    exact pos_of_mul_pos_left hpos (Real.sqrt_nonneg _)
  have hCL (A : ℕ) (hA : 0 < A) : (1 : ℝ) ≤ C ^ 2 * (((A : ℝ) + 1) / (2 * (A : ℝ))) := by
    let L : ℝ := (A : ℝ) + 1
    have hA₀ : 0 < (A : ℝ) := by exact_mod_cast hA
    have hL : 0 < L := by dsimp [L]; positivity
    let e := fun k : ℕ => Real.log (L * ((k : ℝ) + 1) + 1) / (L * ((k : ℝ) + 1))
    have hlimit : Tendsto e atTop (𝓝 0) := by
      have hN : Tendsto (fun k : ℕ => L * ((k : ℝ) + 1) + 1) atTop atTop := by
        refine tendsto_atTop.2 (fun b => ?_)
        obtain ⟨N,hN⟩ := exists_nat_gt (b / L)
        refine eventually_atTop.2 ⟨N, fun k hk => ?_⟩
        have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
        have h := (div_lt_iff₀ hL).mp hN
        nlinarith [mul_le_mul_of_nonneg_left hNk hL.le]
      simpa [e, Function.comp_def] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hN
    have hs (k : ℕ) : 1 ≤ C ^ 2 * (L / (2 * (A : ℝ)) + L ^ 2 * e k) := by
      let m := A * (k + 1)
      let r : ℝ := (k : ℝ) + 1
      let p := sharpPolynomial m k
      have hr : 0 < r := by dsimp [r]; positivity
      have hm : (m : ℝ) = (A : ℝ) * r := by dsimp [m,r]; push_cast; rfl
      have hn : (m : ℝ) + k + 1 = L * r := by rw [hm]; dsimp [L,r]; ring
      have hd : 0 < p.natDegree := by rw [sharpPolynomial_degree]; omega
      have h0 := sharpPolynomial_const_ne m k
      have hD : 1 / L ≤ angularDiscrepancy p := by
        have h := sharpPolynomial_discrepancy m k
        rw [hn] at h
        have he : r / (L * r) = 1 / L := by field_simp [hL.ne', hr.ne']
        exact he ▸ h
      have hP : (1 / L) ^ 2 ≤ C ^ 2 * height p := by
        have h := pow_le_pow_left₀ (show 0 ≤ 1 / L by positivity)
          (hD.trans (hC p hd h0)) 2
        rwa [mul_pow, Real.sq_sqrt (height_nonneg p h0)] at h
      have hH : height p ≤ e k + 1 / (2 * (A : ℝ) * L) := by
        have h := sharpPolynomial_height m k
        rw [show (m : ℝ) + k + 1 + 1 = L * r + 1 by rw [hn], hn, hm] at h
        apply h.trans
        change e k + r ^ 2 / (2 * (L * r) * ((A : ℝ) * r + 1)) ≤ e k + 1 / (2 * (A : ℝ) * L)
        apply add_le_add_right
        calc
          _ ≤ r ^ 2 / (2 * (L * r) * ((A : ℝ) * r)) := by
            apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            gcongr
            linarith
          _ = _ := by field_simp [hA₀.ne', hL.ne', hr.ne']
      calc
        1 = L ^ 2 * (1 / L) ^ 2 := by field_simp [hL.ne']
        _ ≤ L ^ 2 * (C ^ 2 * height p) := mul_le_mul_of_nonneg_left hP (sq_nonneg _)
        _ ≤ L ^ 2 * (C ^ 2 * (e k + 1 / (2 * (A : ℝ) * L))) := by gcongr
        _ = _ := by field_simp [hL.ne', hA₀.ne']; ring
    have hh : Tendsto (fun k : ℕ => C ^ 2 * (L / (2 * (A : ℝ)) + L ^ 2 * e k)) atTop
        (𝓝 (C ^ 2 * (L / (2 * (A : ℝ))))) := by
      simpa using ((hlimit.const_mul (L ^ 2)).const_add (L / (2 * (A : ℝ)))).const_mul (C ^ 2)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hh (Eventually.of_forall hs)
  have hsq : 2 ≤ C ^ 2 := by
    by_contra! hbad
    obtain ⟨A,hA⟩ := exists_nat_gt (C ^ 2 / (2 - C ^ 2) + 1)
    have hden := sub_pos.mpr hbad
    have hA₀ : 0 < (A : ℝ) := by
      linarith [show 0 ≤ C ^ 2 / (2 - C ^ 2) by positivity]
    have hA' : 0 < A := by exact_mod_cast hA₀
    have hbad' := (div_lt_iff₀ hden).1 (show C ^ 2 / (2 - C ^ 2) < (A : ℝ) by linarith)
    have hgood := hCL A hA'
    rw [← mul_div_assoc] at hgood
    have hgood' := (le_div_iff₀ (show 0 < 2 * (A : ℝ) by positivity)).1 hgood
    nlinarith
  apply le_of_pow_le_pow_left₀ two_ne_zero hc.le
  rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end OMA.S_arxiv_2109_11006

open OMA.S_arxiv_2109_11006 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_11006.main := by
  exact ⟨sharp_upper, fun _ h => sharp_lower _ h⟩
