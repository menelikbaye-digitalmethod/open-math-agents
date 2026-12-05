import OMAStatements.S_mo_425892

/-!
# Proof of MathOverflow 425892

Proves `OMA.S_mo_425892.main`: for `f ∈ L¹([-1, 1])` satisfying
`∫ x in (-1 : ℝ)..1, f x * x^n * (x + I)^n = 0` for all `n : ℕ`, we have `f = 0` a.e. on
`[-1, 1]`.

Setting `u(x) = 1 - 2 * I * x` and `w(x) = u(x)^2 = 1 - 4 * x * (x + I)`, the Cauchy transform
`F(z) = ∫ x in (-1)..1, f x / (w(x) - z)` vanishes for `‖z‖ > 10` by finite geometric
expansion and extends analytically across the connected complement `(w '' [-1, 1])ᶜ`.
Integrating `(2 * z * z^k) * F(z^2)` over the circle `C(3, 3)` (which contains `u([-1, 1])`
strictly inside and leaves `-u([-1, 1])` strictly outside) and swapping integrals via Fubini
yields `∫ x in (-1)..1, f x * u(x)^k = 0` for all `k`, hence `∫ x in (-1)..1, f x * x^k = 0`.
Weierstrass polynomial density on `[-1, 1]` and dominated convergence on compact sets give
`f = 0` a.e.
-/

open MeasureTheory Complex Filter Topology
open scoped Interval

private noncomputable def uPar (x : ℝ) : ℂ := (1 : ℂ) - 2 * Complex.I * (x : ℂ)

private noncomputable def wPar (x : ℝ) : ℂ := (uPar x) ^ 2

private noncomputable def Kpar : Set ℂ := wPar '' Set.Icc (-1 : ℝ) 1

private noncomputable def cauchyF (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x in (-1 : ℝ)..1, f x / (wPar x - z)

private lemma wPar_eq_one_sub (x : ℝ) :
    wPar x = 1 - 4 * ((x : ℂ) * ((x : ℂ) + Complex.I)) := by
  dsimp [wPar, uPar]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma wPar_re_im (x : ℝ) :
    (wPar x).re = 1 - 4 * x ^ 2 ∧ (wPar x).im = -4 * x := by
  rw [wPar_eq_one_sub]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  constructor <;> ring

private lemma continuous_uPar : Continuous uPar := by
  unfold uPar
  continuity

private lemma continuous_wPar : Continuous wPar :=
  continuous_uPar.pow 2

private lemma isCompact_Kpar : IsCompact Kpar :=
  isCompact_Icc.image continuous_wPar

private lemma isOpen_KparCompl : IsOpen Kparᶜ :=
  isCompact_Kpar.isClosed.isOpen_compl

private lemma norm_wPar_le {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : ‖wPar x‖ ≤ 5 := by
  have hx1 : x ^ 2 ≤ 1 := by
    have h1 : -1 ≤ x := hx.1
    have h2 : x ≤ 1 := hx.2
    nlinarith
  have hnorm_sq : ‖uPar x‖ ^ 2 = 1 + 4 * x ^ 2 := by
    have hu : uPar x = ((1 : ℝ) : ℂ) + ((-2 * x : ℝ) : ℂ) * Complex.I := by
      dsimp [uPar]; push_cast; ring
    rw [hu, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    ring
  rw [wPar, norm_pow, hnorm_sq]
  linarith

private lemma mem_Kpar_imp {w : ℂ} (hw : w ∈ Kpar) :
    |w.im| ≤ 4 ∧ w.re = 1 - w.im ^ 2 / 4 := by
  rcases hw with ⟨x, hx, rfl⟩
  rcases wPar_re_im x with ⟨hre, him⟩
  rw [hre, him]
  constructor
  · rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hxabs : |x| ≤ 1 := abs_le.mpr hx
    linarith
  · ring

private lemma notMem_Kpar_of_im {w : ℂ} (him : 4 < |w.im|) : w ∉ Kpar :=
  fun hw => not_le.mpr him (mem_Kpar_imp hw).1

private lemma notMem_Kpar_of_re_gt {w : ℂ} (hre : 1 - w.im ^ 2 / 4 < w.re) : w ∉ Kpar :=
  fun hw => not_le.mpr hre (mem_Kpar_imp hw).2.le

private lemma notMem_Kpar_of_re_lt {w : ℂ} (hre : w.re < 1 - w.im ^ 2 / 4) : w ∉ Kpar :=
  fun hw => not_le.mpr hre (mem_Kpar_imp hw).2.ge

private lemma seg_joinedIn {a b : ℂ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • b ∈ Kparᶜ) :
    JoinedIn Kparᶜ a b :=
  ⟨{ toFun := fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b
     continuous_toFun := by continuity
     source' := by simp
     target' := by simp }, fun t => h t t.2⟩

private lemma joinedIn_ten {z : ℂ} (hz : z ∈ Kparᶜ) : JoinedIn Kparᶜ z (10 : ℂ) := by
  by_cases him : 4 < |z.im|
  · let M : ℝ := max 10 z.re
    let zM : ℂ := ⟨M, z.im⟩
    have h1 : JoinedIn Kparᶜ z zM := seg_joinedIn fun t _ =>
      notMem_Kpar_of_im (by
        have him_eq : ((1 - t) • z + t • zM).im = z.im := by
          simp only [zM, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          ring
        rw [him_eq]; exact him)
    have h2 : JoinedIn Kparᶜ zM (10 : ℂ) := seg_joinedIn fun t ht =>
      notMem_Kpar_of_re_gt (by
        have hre_ge : 10 ≤ ((1 - t) • zM + t • (10 : ℂ)).re := by
          have hM10 : 10 ≤ M := le_max_left 10 z.re
          simp only [zM, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
          nlinarith [ht.1, ht.2]
        nlinarith [sq_nonneg ((1 - t) • zM + t • (10 : ℂ)).im])
    exact h1.trans h2
  · have him_le : |z.im| ≤ 4 := not_lt.mp him
    have hne : z.re ≠ 1 - z.im ^ 2 / 4 := by
      intro heq
      apply hz
      let x := -z.im / 4
      have hx : x ∈ Set.Icc (-1 : ℝ) 1 := by
        rcases abs_le.mp him_le with ⟨hlo, hhi⟩
        constructor <;> (dsimp [x]; linarith)
      refine ⟨x, hx, ?_⟩
      apply Complex.ext
      · rw [(wPar_re_im x).1, heq]
        dsimp [x]; ring
      · rw [(wPar_re_im x).2]
        dsimp [x]; ring
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let p1 : ℂ := ⟨-10, z.im⟩
      let p2 : ℂ := ⟨-10, 5⟩
      let p3 : ℂ := ⟨10, 5⟩
      have him_abs : -4 ≤ z.im ∧ z.im ≤ 4 := abs_le.mp him_le
      have h10_lt : (-10 : ℝ) < 1 - z.im ^ 2 / 4 := by nlinarith
      have h1 : JoinedIn Kparᶜ z p1 := seg_joinedIn fun t ht =>
        notMem_Kpar_of_re_lt (by
          have him_eq : ((1 - t) • z + t • p1).im = z.im := by
            simp only [p1, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero]
            ring
          have hre_lt : ((1 - t) • z + t • p1).re < 1 - z.im ^ 2 / 4 := by
            simp only [p1, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero]
            by_cases ht0 : t = 0
            · subst ht0; simpa using hlt
            · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
              have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
              nlinarith
          rw [him_eq]; exact hre_lt)
      have h2 : JoinedIn Kparᶜ p1 p2 := seg_joinedIn fun t ht =>
        notMem_Kpar_of_re_lt (by
          have hre_eq : ((1 - t) • p1 + t • p2).re = -10 := by
            simp only [p1, p2, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero]
            ring
          have him_bd : -4 ≤ ((1 - t) • p1 + t • p2).im ∧ ((1 - t) • p1 + t • p2).im ≤ 5 := by
            simp only [p1, p2, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero]
            constructor <;> nlinarith [ht.1, ht.2, him_abs.1, him_abs.2]
          rw [hre_eq]
          nlinarith [him_bd.1, him_bd.2])
      have h3 : JoinedIn Kparᶜ p2 p3 := seg_joinedIn fun t _ =>
        notMem_Kpar_of_im (by
          have him_eq : ((1 - t) • p2 + t • p3).im = 5 := by
            simp only [p2, p3, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero]
            ring
          rw [him_eq]; norm_num)
      have h4 : JoinedIn Kparᶜ p3 (10 : ℂ) := seg_joinedIn fun t _ =>
        notMem_Kpar_of_re_gt (by
          have hre_eq : ((1 - t) • p3 + t • (10 : ℂ)).re = 10 := by
            simp only [p3, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
            ring
          rw [hre_eq]
          nlinarith [sq_nonneg ((1 - t) • p3 + t • (10 : ℂ)).im])
      exact ((h1.trans h2).trans h3).trans h4
    · let M : ℝ := max 10 z.re
      let zM : ℂ := ⟨M, z.im⟩
      have h1 : JoinedIn Kparᶜ z zM := seg_joinedIn fun t ht =>
        notMem_Kpar_of_re_gt (by
          have him_eq : ((1 - t) • z + t • zM).im = z.im := by
            simp only [zM, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero]
            ring
          have hre_gt : 1 - z.im ^ 2 / 4 < ((1 - t) • z + t • zM).re := by
            have hM : 1 - z.im ^ 2 / 4 < M := lt_of_le_of_lt
              (by nlinarith [sq_nonneg z.im] : 1 - z.im ^ 2 / 4 ≤ 1)
              (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 10) (le_max_left 10 z.re))
            simp only [zM, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero]
            by_cases ht0 : t = 0
            · subst ht0; simpa using hgt
            · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
              have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
              nlinarith
          rw [him_eq]; exact hre_gt)
      have h2 : JoinedIn Kparᶜ zM (10 : ℂ) := seg_joinedIn fun t ht =>
        notMem_Kpar_of_re_gt (by
          have hre_ge : 10 ≤ ((1 - t) • zM + t • (10 : ℂ)).re := by
            have hM10 : 10 ≤ M := le_max_left 10 z.re
            simp only [zM, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
            nlinarith [ht.1, ht.2]
          nlinarith [sq_nonneg ((1 - t) • zM + t • (10 : ℂ)).im])
      exact h1.trans h2

private lemma isPreconnected_KparCompl : IsPreconnected Kparᶜ := by
  have h10 : (10 : ℂ) ∈ Kparᶜ := notMem_Kpar_of_re_gt (by norm_num)
  have hpc : IsPathConnected Kparᶜ :=
    ⟨10, h10, fun _ hy => (joinedIn_ten hy).symm⟩
  exact hpc.isConnected.isPreconnected

private lemma intervalIntegrable_f {f : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Icc (-1 : ℝ) 1) volume) :
    IntervalIntegrable f volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  exact hf.mono_set Set.Ioc_subset_Icc_self

private lemma cauchyF_analyticOnNhd (f : ℝ → ℂ)
    (hf : IntegrableOn f (Set.Icc (-1 : ℝ) 1) volume) :
    AnalyticOnNhd ℂ (cauchyF f) Kparᶜ := by
  refine DifferentiableOn.analyticOnNhd ?_ isOpen_KparCompl
  intro z₀ hz₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_KparCompl z₀ hz₀
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr_pos
  have hδ2 : r = 2 * δ := by dsimp [δ]; ring
  have hdist_ge : ∀ z ∈ Metric.ball z₀ δ, ∀ x ∈ Set.Icc (-1 : ℝ) 1, δ ≤ ‖wPar x - z‖ := by
    intro z hz x hx
    have hw : wPar x ∉ Metric.ball z₀ r := fun h => hr_sub h ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, not_lt, dist_eq_norm] at hw
    have hzz₀ : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have htri : ‖wPar x - z₀‖ ≤ ‖wPar x - z‖ + ‖z - z₀‖ := by
      have heq : wPar x - z₀ = (wPar x - z) + (z - z₀) := by ring
      rw [heq]
      exact norm_add_le _ _
    linarith
  have hf_int : IntervalIntegrable f volume (-1) 1 := intervalIntegrable_f hf
  have hf_ae : AEStronglyMeasurable f (volume.restrict (Ι (-1) 1)) := by
    rw [Set.uIoc_of_le (by norm_num)]
    exact (hf.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (fun x => f x / (wPar x - z)) (volume.restrict (Ι (-1) 1)) := by
    refine Filter.Eventually.mono (Metric.ball_mem_nhds z₀ hδ) fun z _ => ?_
    simp_rw [div_eq_mul_inv]
    exact hf_ae.mul (continuous_wPar.sub continuous_const).measurable.inv.aestronglyMeasurable
  have hF_int : IntervalIntegrable (fun x => f x / (wPar x - z₀)) volume (-1) 1 := by
    refine (hf_int.norm.const_mul δ⁻¹).mono_fun ?_ ?_
    · simp_rw [div_eq_mul_inv]
      exact hf_ae.mul (continuous_wPar.sub continuous_const).measurable.inv.aestronglyMeasurable
    · change ∀ᵐ x ∂(volume.restrict (Ι (-1) 1)),
        ‖f x / (wPar x - z₀)‖ ≤ ‖δ⁻¹ * ‖f x‖‖
      rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le (by norm_num)]
      refine Filter.Eventually.of_forall fun x hx => ?_
      have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self hx
      have hge := hdist_ge z₀ (Metric.mem_ball_self hδ) x hxIcc
      rw [norm_div, div_eq_inv_mul]
      calc ‖wPar x - z₀‖⁻¹ * ‖f x‖
          ≤ δ⁻¹ * ‖f x‖ := mul_le_mul_of_nonneg_right (inv_anti₀ hδ hge) (norm_nonneg _)
        _ = ‖δ⁻¹ * ‖f x‖‖ := (Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hδ.le) (norm_nonneg _))).symm
  have hF'_meas : AEStronglyMeasurable (fun x => f x / (wPar x - z₀) ^ 2)
      (volume.restrict (Ι (-1) 1)) := by
    simp_rw [div_eq_mul_inv]
    exact hf_ae.mul ((continuous_wPar.sub continuous_const).pow 2).measurable.inv.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume, x ∈ Ι (-1) 1 → ∀ z ∈ Metric.ball z₀ δ,
      ‖f x / (wPar x - z) ^ 2‖ ≤ (δ ^ 2)⁻¹ * ‖f x‖ := by
    rw [Set.uIoc_of_le (by norm_num)]
    refine Filter.Eventually.of_forall fun x hx z hz => ?_
    have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self hx
    have hge := hdist_ge z hz x hxIcc
    rw [norm_div, norm_pow, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hge 2)) (norm_nonneg _)
  have bound_int : IntervalIntegrable (fun x => (δ ^ 2)⁻¹ * ‖f x‖) volume (-1) 1 :=
    hf_int.norm.const_mul _
  have h_diff : ∀ᵐ x ∂volume, x ∈ Ι (-1) 1 → ∀ z ∈ Metric.ball z₀ δ,
      HasDerivAt (fun w => f x / (wPar x - w)) (f x / (wPar x - z) ^ 2) z := by
    rw [Set.uIoc_of_le (by norm_num)]
    refine Filter.Eventually.of_forall fun x hx z hz => ?_
    have hge := hdist_ge z hz x (Set.Ioc_subset_Icc_self hx)
    have hne : wPar x - z ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hδ hge).ne'
    have hsub : HasDerivAt (fun w => wPar x - w) (-1) z := by
      rw [show (fun w => wPar x - w) = (fun _ => wPar x) - id from rfl,
        show (-1 : ℂ) = 0 - 1 from by ring]
      exact (hasDerivAt_const z (wPar x)).sub (hasDerivAt_id z)
    have hinv : HasDerivAt (fun w => (wPar x - w)⁻¹) (((wPar x - z) ^ 2)⁻¹) z := by
      rw [show ((wPar x - z) ^ 2)⁻¹ = -(-1 : ℂ) / (wPar x - z) ^ 2 from by simp]
      exact hsub.inv hne
    simp_rw [div_eq_mul_inv]
    exact hinv.const_mul (f x)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ hδ) hF_meas hF_int hF'_meas h_bound bound_int h_diff).2.differentiableAt.differentiableWithinAt

private lemma integral_f_mul_wPar_pow {f : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Icc (-1 : ℝ) 1) volume)
    (hmom : ∀ n : ℕ, (∫ x in (-1 : ℝ)..1, f x * (x : ℂ) ^ n * ((x : ℂ) + Complex.I) ^ n) = 0)
    (n : ℕ) : (∫ x in (-1 : ℝ)..1, f x * (wPar x) ^ n) = 0 := by
  have hf_int := intervalIntegrable_f hf
  have hpow : ∀ x : ℝ, f x * (wPar x) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        ((-4 : ℂ) ^ j * (Nat.choose n j : ℂ)) *
          (f x * (x : ℂ) ^ j * ((x : ℂ) + Complex.I) ^ j) := by
    intro x
    rw [wPar_eq_one_sub, sub_eq_add_neg, add_comm (1 : ℂ), add_pow]
    simp only [one_pow, mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hneg : -(4 * ((x : ℂ) * ((x : ℂ) + Complex.I))) =
        (-4 : ℂ) * ((x : ℂ) * ((x : ℂ) + Complex.I)) := by ring
    rw [hneg, mul_pow, mul_pow]
    ring
  simp_rw [hpow]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, hmom j, mul_zero]
  · intro j _
    have hcont : Continuous (fun x : ℝ =>
        ((-4 : ℂ) ^ j * (Nat.choose n j : ℂ)) * ((x : ℂ) ^ j * ((x : ℂ) + Complex.I) ^ j)) := by
      continuity
    have h_eq : (fun x : ℝ => ((-4 : ℂ) ^ j * (Nat.choose n j : ℂ)) *
        (f x * (x : ℂ) ^ j * ((x : ℂ) + Complex.I) ^ j)) =
        (fun x : ℝ => f x * (((-4 : ℂ) ^ j * (Nat.choose n j : ℂ)) *
          ((x : ℂ) ^ j * ((x : ℂ) + Complex.I) ^ j))) := by
      ext x; ring
    rw [h_eq]
    exact hf_int.mul_continuousOn hcont.continuousOn

private lemma cauchyF_eq_zero_of_norm_gt {f : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Icc (-1 : ℝ) 1) volume)
    (hmom : ∀ n : ℕ, (∫ x in (-1 : ℝ)..1, f x * (x : ℂ) ^ n * ((x : ℂ) + Complex.I) ^ n) = 0)
    {z : ℂ} (hz : 10 < ‖z‖) : cauchyF f z = 0 := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hf_int := intervalIntegrable_f hf
  have hw_ne : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 5 ≤ ‖wPar x - z‖ := by
    intro x hx
    have hw5 := norm_wPar_le hx
    have htri : ‖z‖ ≤ ‖wPar x - z‖ + ‖wPar x‖ := by
      have heq : z = -(wPar x - z) + wPar x := by ring
      calc ‖z‖ = ‖-(wPar x - z) + wPar x‖ := by rw [← heq]
        _ ≤ ‖-(wPar x - z)‖ + ‖wPar x‖ := norm_add_le _ _
        _ = ‖wPar x - z‖ + ‖wPar x‖ := by rw [norm_neg]
    linarith
  have hgeom : ∀ N : ℕ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      (wPar x - z)⁻¹ =
        -(∑ n ∈ Finset.range N, (wPar x) ^ n / z ^ (n + 1)) +
          (wPar x / z) ^ N / (wPar x - z) := by
    intro N x hx
    have hwz : wPar x - z ≠ 0 := norm_ne_zero_iff.mp (by linarith [hw_ne x hx])
    have hgs := geom_sum_mul (wPar x / z) N
    have hmul : (wPar x - z) * (-(∑ n ∈ Finset.range N, (wPar x) ^ n / z ^ (n + 1)) +
        (wPar x / z) ^ N / (wPar x - z)) = 1 := by
      have hsum_eq : (wPar x - z) * ∑ n ∈ Finset.range N, (wPar x) ^ n / z ^ (n + 1) =
          -(1 - wPar x / z) * ∑ n ∈ Finset.range N, (wPar x / z) ^ n := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [div_pow, pow_succ]
        field_simp
        ring
      calc (wPar x - z) * (-(∑ n ∈ Finset.range N, (wPar x) ^ n / z ^ (n + 1)) +
            (wPar x / z) ^ N / (wPar x - z))
          = -( (wPar x - z) * ∑ n ∈ Finset.range N, (wPar x) ^ n / z ^ (n + 1) ) +
              (wPar x - z) * ((wPar x / z) ^ N / (wPar x - z)) := by ring
        _ = (1 - wPar x / z) * ∑ n ∈ Finset.range N, (wPar x / z) ^ n + (wPar x / z) ^ N := by
            rw [hsum_eq, mul_div_cancel₀ _ hwz]
            ring
        _ = (1 - (wPar x / z) ^ N) + (wPar x / z) ^ N := by
            rw [← neg_sub (wPar x / z) 1, neg_mul, mul_comm (wPar x / z - 1), hgs]
            ring
        _ = 1 := by ring
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  let C0 : ℝ := 5⁻¹ * ∫ x in (-1 : ℝ)..1, ‖f x‖
  have hbound : ∀ N : ℕ, ‖cauchyF f z‖ ≤ C0 * (2⁻¹ : ℝ) ^ N := by
    intro N
    have h_eq : ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x / (wPar x - z) =
        -(∑ n ∈ Finset.range N, (z ^ (n + 1))⁻¹ * (f x * (wPar x) ^ n)) +
          f x * ((wPar x / z) ^ N / (wPar x - z)) := by
      intro x hx
      rw [div_eq_mul_inv, hgeom N x hx, mul_add, mul_neg, Finset.mul_sum]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
    have hF_eq : cauchyF f z =
        ∫ x in (-1 : ℝ)..1,
          (-(∑ n ∈ Finset.range N, (z ^ (n + 1))⁻¹ * (f x * (wPar x) ^ n)) +
            f x * ((wPar x / z) ^ N / (wPar x - z))) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      exact h_eq x hx
    have hint_sum : IntervalIntegrable
        (fun x => ∑ n ∈ Finset.range N, (z ^ (n + 1))⁻¹ * (f x * (wPar x) ^ n)) volume (-1) 1 := by
      have h_sum_eq : (fun x => ∑ n ∈ Finset.range N, (z ^ (n + 1))⁻¹ * (f x * (wPar x) ^ n)) =
          ∑ n ∈ Finset.range N, fun x => (z ^ (n + 1))⁻¹ * (f x * (wPar x) ^ n) := by
        ext x; simp
      rw [h_sum_eq]
      refine IntervalIntegrable.sum (Finset.range N) fun n _ => ?_
      exact (hf_int.mul_continuousOn ((continuous_wPar.pow n).continuousOn)).const_mul _
    have hint_neg : IntervalIntegrable
        (fun x => -(∑ n ∈ Finset.range N, (z ^ (n + 1))⁻¹ * (f x * (wPar x) ^ n))) volume (-1) 1 :=
      hint_sum.neg
    have hint_rem : IntervalIntegrable
        (fun x => f x * ((wPar x / z) ^ N / (wPar x - z))) volume (-1) 1 := by
      refine (hf_int.norm.const_mul (5⁻¹ * (2⁻¹ : ℝ) ^ N)).mono_fun ?_ ?_
      · have hf_ae : AEStronglyMeasurable f (volume.restrict (Ι (-1) 1)) := by
          rw [Set.uIoc_of_le (by norm_num)]
          exact (hf.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable
        have hcont : Measurable (fun x : ℝ => (wPar x / z) ^ N / (wPar x - z)) :=
          (((continuous_wPar.div_const z).pow N).measurable).div
            (continuous_wPar.sub continuous_const).measurable
        exact hf_ae.mul hcont.aestronglyMeasurable
      · change ∀ᵐ x ∂(volume.restrict (Ι (-1) 1)),
          ‖f x * ((wPar x / z) ^ N / (wPar x - z))‖ ≤ ‖(5⁻¹ * (2⁻¹ : ℝ) ^ N) * ‖f x‖‖
        rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le (by norm_num)]
        refine Filter.Eventually.of_forall fun x hx => ?_
        have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self hx
        have hratio : ‖wPar x / z‖ ≤ 2⁻¹ := by
          rw [norm_div, div_le_iff₀ (by linarith)]
          linarith [norm_wPar_le hxIcc]
        have hge5 := hw_ne x hxIcc
        rw [norm_mul, norm_div, norm_pow]
        have h1 : ‖wPar x / z‖ ^ N / ‖wPar x - z‖ ≤ 5⁻¹ * (2⁻¹ : ℝ) ^ N := by
          rw [div_eq_inv_mul]
          exact mul_le_mul (inv_anti₀ (by norm_num) hge5)
            (pow_le_pow_left₀ (norm_nonneg _) hratio N) (by positivity) (by positivity)
        calc ‖f x‖ * (‖wPar x / z‖ ^ N / ‖wPar x - z‖)
            ≤ ‖f x‖ * (5⁻¹ * (2⁻¹ : ℝ) ^ N) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
          _ = 5⁻¹ * (2⁻¹ : ℝ) ^ N * ‖f x‖ := by ring
          _ = ‖(5⁻¹ * (2⁻¹ : ℝ) ^ N) * ‖f x‖‖ := (Real.norm_of_nonneg (by positivity)).symm
    have hsum_int : ∫ x in (-1 : ℝ)..1,
        ∑ n ∈ Finset.range N, (z ^ (n + 1))⁻¹ * (f x * (wPar x) ^ n) =
        ∑ n ∈ Finset.range N, ∫ x in (-1 : ℝ)..1, (z ^ (n + 1))⁻¹ * (f x * (wPar x) ^ n) :=
      intervalIntegral.integral_finsetSum fun n _ =>
        (hf_int.mul_continuousOn ((continuous_wPar.pow n).continuousOn)).const_mul _
    rw [hF_eq, intervalIntegral.integral_add hint_neg hint_rem, intervalIntegral.integral_neg,
      hsum_int]
    have hzero_sum : ∑ n ∈ Finset.range N,
        ∫ x in (-1 : ℝ)..1, (z ^ (n + 1))⁻¹ * (f x * (wPar x) ^ n) = 0 := by
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_f_mul_wPar_pow hf hmom n, mul_zero]
    rw [hzero_sum, neg_zero, zero_add]
    have hnorm_le := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun x => f x * ((wPar x / z) ^ N / (wPar x - z))) (by norm_num : (-1 : ℝ) ≤ 1)
    have hpt : ∫ x in (-1 : ℝ)..1, ‖f x * ((wPar x / z) ^ N / (wPar x - z))‖ ≤
        ∫ x in (-1 : ℝ)..1, (5⁻¹ * (2⁻¹ : ℝ) ^ N) * ‖f x‖ := by
      refine intervalIntegral.integral_mono_on (by norm_num) hint_rem.norm
        (hf_int.norm.const_mul _) fun x hx => ?_
      have hratio : ‖wPar x / z‖ ≤ 2⁻¹ := by
        rw [norm_div, div_le_iff₀ (by linarith)]
        linarith [norm_wPar_le hx]
      have hge5 := hw_ne x hx
      rw [norm_mul, norm_div, norm_pow]
      have h1 : ‖wPar x / z‖ ^ N / ‖wPar x - z‖ ≤ 5⁻¹ * (2⁻¹ : ℝ) ^ N := by
        rw [div_eq_inv_mul]
        exact mul_le_mul (inv_anti₀ (by norm_num) hge5)
          (pow_le_pow_left₀ (norm_nonneg _) hratio N) (by positivity) (by positivity)
      calc ‖f x‖ * (‖wPar x / z‖ ^ N / ‖wPar x - z‖)
          ≤ ‖f x‖ * (5⁻¹ * (2⁻¹ : ℝ) ^ N) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = (5⁻¹ * (2⁻¹ : ℝ) ^ N) * ‖f x‖ := by ring
    refine hnorm_le.trans (hpt.trans_eq ?_)
    rw [intervalIntegral.integral_const_mul]
    dsimp [C0]
    ring
  have h2pow : Tendsto (fun N : ℕ => (2⁻¹ : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htend : Tendsto (fun N : ℕ => C0 * (2⁻¹ : ℝ) ^ N) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul h2pow
  have hle0 : ‖cauchyF f z‖ ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hbound)
  exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))

private lemma cauchyF_eqOn_zero {f : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Icc (-1 : ℝ) 1) volume)
    (hmom : ∀ n : ℕ, (∫ x in (-1 : ℝ)..1, f x * (x : ℂ) ^ n * ((x : ℂ) + Complex.I) ^ n) = 0) :
    Set.EqOn (cauchyF f) 0 Kparᶜ := by
  have han := cauchyF_analyticOnNhd f hf
  have h11 : (11 : ℂ) ∈ Kparᶜ := notMem_Kpar_of_re_gt (by norm_num)
  have hev : cauchyF f =ᶠ[𝓝 (11 : ℂ)] 0 := by
    refine Filter.Eventually.mono (Metric.ball_mem_nhds (11 : ℂ) zero_lt_one) fun z hz => ?_
    have hz11 : ‖z - 11‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hnorm : 10 < ‖z‖ := by
      have h11n : (11 : ℝ) = ‖(11 : ℂ)‖ := by norm_num
      have htri : ‖(11 : ℂ)‖ ≤ ‖z‖ + ‖z - 11‖ := by
        have heq : (11 : ℂ) = z - (z - 11) := by ring
        calc ‖(11 : ℂ)‖ = ‖z - (z - 11)‖ := by rw [← heq]
          _ ≤ ‖z‖ + ‖z - 11‖ := norm_sub_le _ _
      linarith
    exact cauchyF_eq_zero_of_norm_gt hf hmom hnorm
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_KparCompl h11 hev

private lemma uPar_mem_ball {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    uPar x ∈ Metric.ball (3 : ℂ) 3 ∧ ‖uPar x - 3‖ ≤ 29 / 10 := by
  have hx1 : x ^ 2 ≤ 1 := by
    have h1 : -1 ≤ x := hx.1
    have h2 : x ≤ 1 := hx.2
    nlinarith
  have hsq : ‖uPar x - 3‖ ^ 2 = 4 + 4 * x ^ 2 := by
    have hu : uPar x - 3 = ((-2 : ℝ) : ℂ) + ((-2 * x : ℝ) : ℂ) * Complex.I := by
      dsimp [uPar]; push_cast; ring
    rw [hu, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    ring
  have hle8 : ‖uPar x - 3‖ ^ 2 ≤ 8 := by linarith
  have h1 : ‖uPar x - 3‖ < 3 := by nlinarith [norm_nonneg (uPar x - 3)]
  have h2 : ‖uPar x - 3‖ ≤ 29 / 10 := by nlinarith [norm_nonneg (uPar x - 3)]
  exact ⟨by simpa [Metric.mem_ball, dist_eq_norm] using h1, h2⟩

private lemma neg_uPar_norm_ge {x : ℝ} : 4 ≤ ‖-uPar x - 3‖ := by
  have hsq : ‖-uPar x - 3‖ ^ 2 = 16 + 4 * x ^ 2 := by
    have hu : -uPar x - 3 = ((-4 : ℝ) : ℂ) + ((2 * x : ℝ) : ℂ) * Complex.I := by
      dsimp [uPar]; push_cast; ring
    rw [hu, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    ring
  have h16 : (16 : ℝ) ≤ ‖-uPar x - 3‖ ^ 2 := by linarith [sq_nonneg x]
  nlinarith [norm_nonneg (-uPar x - 3)]

private lemma sphere_three_bounds {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    {z : ℂ} (hz : z ∈ Metric.sphere (3 : ℂ) 3) :
    (1 / 10 : ℝ) ≤ ‖z - uPar x‖ ∧ (1 : ℝ) ≤ ‖z + uPar x‖ ∧
      (1 / 10 : ℝ) ≤ ‖wPar x - z ^ 2‖ ∧ z ^ 2 ∈ Kparᶜ := by
  have hz3 : ‖z - 3‖ = 3 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
  have hu := (uPar_mem_ball hx).2
  have hzu : (1 / 10 : ℝ) ≤ ‖z - uPar x‖ := by
    have htri : ‖z - 3‖ ≤ ‖z - uPar x‖ + ‖uPar x - 3‖ := by
      have heq : z - 3 = (z - uPar x) + (uPar x - 3) := by ring
      rw [heq]; exact norm_add_le _ _
    linarith
  have hneg := neg_uPar_norm_ge (x := x)
  have hzp : (1 : ℝ) ≤ ‖z + uPar x‖ := by
    have htri : ‖-uPar x - 3‖ ≤ ‖z - 3‖ + ‖z + uPar x‖ := by
      have heq : -uPar x - 3 = (z - 3) - (z + uPar x) := by ring
      calc ‖-uPar x - 3‖ = ‖(z - 3) - (z + uPar x)‖ := by rw [← heq]
        _ ≤ ‖z - 3‖ + ‖z + uPar x‖ := norm_sub_le _ _
    linarith
  have hwz : ‖wPar x - z ^ 2‖ = ‖z - uPar x‖ * ‖z + uPar x‖ := by
    have heq : wPar x - z ^ 2 = -(z - uPar x) * (z + uPar x) := by
      dsimp [wPar]; ring
    rw [heq, norm_mul, norm_neg]
  have hw_ge : (1 / 10 : ℝ) ≤ ‖wPar x - z ^ 2‖ := by
    rw [hwz]
    have h1 := mul_le_mul hzu hzp (by norm_num) (by linarith)
    linarith
  have hz_not : z ^ 2 ∉ Kpar := by
    rintro ⟨y, hy, hyz⟩
    have hprod : (z - uPar y) * (z + uPar y) = 0 := by
      have heq : (z - uPar y) * (z + uPar y) = z ^ 2 - wPar y := by dsimp [wPar]; ring
      rw [heq, hyz, sub_self]
    rcases mul_eq_zero.mp hprod with h0 | h0
    · have hzu' : z = uPar y := sub_eq_zero.mp h0
      have hball := (uPar_mem_ball hy).1
      rw [← hzu'] at hball
      rw [Metric.mem_ball, dist_eq_norm, hz3] at hball
      linarith
    · have hzu' : z = -uPar y := eq_neg_of_add_eq_zero_left h0
      have hge4 := neg_uPar_norm_ge (x := y)
      rw [← hzu'] at hge4
      linarith [hz3]
  exact ⟨hzu, hzp, hw_ge, hz_not⟩

private lemma circleIntegral_kernel (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (∮ z in C((3 : ℂ), (3 : ℝ)), (2 * z * z ^ k) / (wPar x - z ^ 2)) =
      -(2 * Real.pi * Complex.I * (uPar x) ^ k) := by
  let g1 : ℂ → ℂ := fun z => z ^ k / (z - uPar x)
  let g2 : ℂ → ℂ := fun z => z ^ k / (z + uPar x)
  have heq : Set.EqOn (fun z => (2 * z * z ^ k) / (wPar x - z ^ 2)) (-(g1 + g2))
      (Metric.sphere (3 : ℂ) 3) := by
    intro z hz
    have hb := sphere_three_bounds hx hz
    have hne1 : z - uPar x ≠ 0 := norm_ne_zero_iff.mp (by linarith [hb.1])
    have hne2 : z + uPar x ≠ 0 := norm_ne_zero_iff.mp (by linarith [hb.2.1])
    have hneW : wPar x - z ^ 2 ≠ 0 := norm_ne_zero_iff.mp (by linarith [hb.2.2.1])
    have hw_eq : wPar x - z ^ 2 = -(z - uPar x) * (z + uPar x) := by dsimp [wPar]; ring
    simp only [Pi.neg_apply, Pi.add_apply, g1, g2]
    rw [hw_eq]
    field_simp
    ring
  have hg1_cont : ContinuousOn g1 (Metric.sphere (3 : ℂ) 3) := by
    refine ContinuousOn.div (continuous_pow k).continuousOn
      (continuous_id.sub continuous_const).continuousOn fun z hz => ?_
    exact norm_ne_zero_iff.mp (by linarith [(sphere_three_bounds hx hz).1])
  have hg2_cont : ContinuousOn g2 (Metric.sphere (3 : ℂ) 3) := by
    refine ContinuousOn.div (continuous_pow k).continuousOn
      (continuous_id.add continuous_const).continuousOn fun z hz => ?_
    exact norm_ne_zero_iff.mp (by linarith [(sphere_three_bounds hx hz).2.1])
  have hg1_int : CircleIntegrable g1 (3 : ℂ) 3 := hg1_cont.circleIntegrable (by norm_num)
  have hg2_int : CircleIntegrable g2 (3 : ℂ) 3 := hg2_cont.circleIntegrable (by norm_num)
  have h1 : (∮ z in C((3 : ℂ), (3 : ℝ)), g1 z) = 2 * Real.pi * Complex.I * (uPar x) ^ k := by
    exact Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
      Set.countable_empty (uPar_mem_ball hx).1 (continuous_pow k).continuousOn
      fun z _ => (differentiableAt_id.pow k)
  have h2 : (∮ z in C((3 : ℂ), (3 : ℝ)), g2 z) = 0 := by
    let hfun : ℂ → ℂ := fun z => (z - 3) * z ^ k / (z + uPar x)
    have hpos_den : ∀ z ∈ Metric.closedBall (3 : ℂ) 3, z + uPar x ≠ 0 := by
      intro z hz
      have hz3 : ‖z - 3‖ ≤ 3 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hge4 := neg_uPar_norm_ge (x := x)
      have htri : ‖-uPar x - 3‖ ≤ ‖z - 3‖ + ‖z + uPar x‖ := by
        have hq : -uPar x - 3 = (z - 3) - (z + uPar x) := by ring
        calc ‖-uPar x - 3‖ = ‖(z - 3) - (z + uPar x)‖ := by rw [← hq]
          _ ≤ ‖z - 3‖ + ‖z + uPar x‖ := norm_sub_le _ _
      exact norm_ne_zero_iff.mp (by linarith)
    have hcont : ContinuousOn hfun (Metric.closedBall (3 : ℂ) 3) := by
      refine ContinuousOn.div
        ((continuous_id.sub continuous_const).mul (continuous_pow k)).continuousOn
        (continuous_id.add continuous_const).continuousOn hpos_den
    have hdiff : ∀ z ∈ Metric.ball (3 : ℂ) 3 \ ∅, DifferentiableAt ℂ hfun z := by
      intro z hz
      refine (((differentiableAt_id.sub_const 3).mul (differentiableAt_id.pow k))).div
        (differentiableAt_id.add_const (uPar x))
        (hpos_den z (Metric.ball_subset_closedBall hz.1))
    have hcongr2 : (∮ z in C((3 : ℂ), (3 : ℝ)), g2 z) =
        (∮ z in C((3 : ℂ), (3 : ℝ)), hfun z / (z - 3)) := by
      refine circleIntegral.integral_congr (by norm_num) fun z hz => ?_
      have hne3 : z - 3 ≠ 0 := by
        have hz3 : ‖z - 3‖ = 3 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
        exact norm_ne_zero_iff.mp (by linarith)
      simp only [g2, hfun]
      field_simp
    have h3 : (3 : ℂ) ∈ Metric.ball (3 : ℂ) 3 := Metric.mem_ball_self (by norm_num)
    rw [hcongr2, Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
      Set.countable_empty h3 hcont hdiff]
    simp [hfun]
  rw [circleIntegral.integral_congr (by norm_num) heq]
  have heq_neg : (∮ z in C((3 : ℂ), (3 : ℝ)), (-(g1 + g2)) z) =
      -(∮ z in C((3 : ℂ), (3 : ℝ)), (g1 + g2) z) := by
    simp only [circleIntegral, Pi.neg_apply, smul_neg, intervalIntegral.integral_neg]
  have heq_add : (∮ z in C((3 : ℂ), (3 : ℝ)), (g1 + g2) z) =
      (∮ z in C((3 : ℂ), (3 : ℝ)), g1 z) + (∮ z in C((3 : ℂ), (3 : ℝ)), g2 z) := by
    simp only [circleIntegral, Pi.add_apply, smul_add]
    exact intervalIntegral.integral_add hg1_int.out hg2_int.out
  rw [heq_neg, heq_add, h1, h2, add_zero]

private lemma integral_f_mul_uPar_pow {f : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Icc (-1 : ℝ) 1) volume)
    (hmom : ∀ n : ℕ, (∫ x in (-1 : ℝ)..1, f x * (x : ℂ) ^ n * ((x : ℂ) + Complex.I) ^ n) = 0)
    (k : ℕ) : (∫ x in (-1 : ℝ)..1, f x * (uPar x) ^ k) = 0 := by
  have hF0 := cauchyF_eqOn_zero hf hmom
  have hcircle0 : (∮ z in C((3 : ℂ), (3 : ℝ)), (2 * z * z ^ k) * cauchyF f (z ^ 2)) = 0 := by
    calc (∮ z in C((3 : ℂ), (3 : ℝ)), (2 * z * z ^ k) * cauchyF f (z ^ 2))
        = ∮ z in C((3 : ℂ), (3 : ℝ)), (0 : ℂ) := by
          refine circleIntegral.integral_congr (by norm_num) fun z hz => ?_
          have hzK : z ^ 2 ∈ Kparᶜ := (sphere_three_bounds (x := 0) (by norm_num) hz).2.2.2
          rw [hF0 hzK, Pi.zero_apply, mul_zero]
      _ = 0 := by simp [circleIntegral]
  let Sθ : Set ℝ := Set.Icc 0 (2 * Real.pi)
  let Sx : Set ℝ := Set.Icc (-1 : ℝ) 1
  let μθ : Measure ℝ := volume.restrict Sθ
  let μx : Measure ℝ := volume.restrict Sx
  let A : ℝ → ℂ := fun θ =>
    deriv (circleMap (3 : ℂ) 3) θ * (2 * circleMap 3 3 θ * (circleMap 3 3 θ) ^ k)
  let Φ : ℝ → ℝ → ℂ := fun θ x => A θ * (f x / (wPar x - (circleMap 3 3 θ) ^ 2))
  have hcircle_eq : (∮ z in C((3 : ℂ), (3 : ℝ)), (2 * z * z ^ k) * cauchyF f (z ^ 2)) =
      ∫ θ in Sθ, ∫ x in Sx, Φ θ x := by
    rw [circleIntegral_def_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun θ _ => ?_
    simp only [smul_eq_mul, cauchyF]
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      Measure.restrict_congr_set Ioc_ae_eq_Icc, ← mul_assoc, ← integral_const_mul]
  have hA_cont : Continuous A := by
    have hA_eq : A = fun θ => (circleMap 0 3 θ * Complex.I) *
        (2 * circleMap 3 3 θ * (circleMap 3 3 θ) ^ k) := by
      ext θ
      dsimp [A]
      rw [deriv_circleMap]
    rw [hA_eq]
    exact ((continuous_circleMap 0 3).mul continuous_const).mul
      ((continuous_const.mul (continuous_circleMap 3 3)).mul ((continuous_circleMap 3 3).pow k))
  have hΦ_int : Integrable (Function.uncurry Φ) (μθ.prod μx) := by
    obtain ⟨CA, hCA⟩ : ∃ CA : ℝ, 0 ≤ CA ∧ ∀ θ ∈ Sθ, ‖A θ‖ ≤ CA := by
      have hcomp : IsCompact (A '' Sθ) := isCompact_Icc.image hA_cont
      obtain ⟨CA, hCA⟩ := isCompact_Icc.bddAbove_image hA_cont.norm.continuousOn
      refine ⟨max 0 CA, le_max_left _ _, fun θ hθ => ?_⟩
      exact (hCA ⟨θ, hθ, rfl⟩).trans (le_max_right _ _)
    have hμθ_fin : IsFiniteMeasure μθ := by
      dsimp only [μθ, Sθ]
      infer_instance
    have hf_snd : Integrable (fun p : ℝ × ℝ => 10 * CA * ‖f p.2‖) (μθ.prod μx) := by
      dsimp only [μx, Sx]
      exact (hf.norm.const_mul (10 * CA)).comp_snd μθ
    refine hf_snd.mono ?_ ?_
    · have hf_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2) (μθ.prod μx) :=
        hf.aestronglyMeasurable.comp_snd
      have hnum_meas : Measurable (fun p : ℝ × ℝ => A p.1) :=
        hA_cont.measurable.comp measurable_fst
      have hden_meas : Measurable (fun p : ℝ × ℝ => (wPar p.2 - (circleMap 3 3 p.1) ^ 2)⁻¹) :=
        ((continuous_wPar.comp continuous_snd).sub
          (((continuous_circleMap 3 3).comp continuous_fst).pow 2)).measurable.inv
      have h_eq : Function.uncurry Φ = fun p : ℝ × ℝ =>
          A p.1 * (f p.2 * (wPar p.2 - (circleMap 3 3 p.1) ^ 2)⁻¹) := by
        ext ⟨θ, x⟩; simp [Φ, div_eq_mul_inv]
      rw [h_eq]
      exact hnum_meas.aestronglyMeasurable.mul (hf_meas.mul hden_meas.aestronglyMeasurable)
    · have hmem_ae : ∀ᵐ p : ℝ × ℝ ∂(μθ.prod μx), p.1 ∈ Sθ ∧ p.2 ∈ Sx := by
        dsimp only [μθ, μx]
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
      refine hmem_ae.mono fun ⟨θ, x⟩ ⟨hθ, hx⟩ => ?_
      have hsph : circleMap 3 3 θ ∈ Metric.sphere (3 : ℂ) 3 :=
        circleMap_mem_sphere 3 (by norm_num) θ
      have hge10 := (sphere_three_bounds hx hsph).2.2.1
      have hinv10 : ‖(wPar x - (circleMap 3 3 θ) ^ 2)⁻¹‖ ≤ 10 := by
        rw [norm_inv]
        have heq10 : (10 : ℝ) = (1 / 10 : ℝ)⁻¹ := by norm_num
        rw [heq10]
        exact inv_anti₀ (by norm_num) hge10
      dsimp [Function.uncurry, Φ]
      rw [norm_mul, norm_div]
      calc ‖A θ‖ * (‖f x‖ / ‖wPar x - (circleMap 3 3 θ) ^ 2‖)
          = ‖A θ‖ * ‖(wPar x - (circleMap 3 3 θ) ^ 2)⁻¹‖ * ‖f x‖ := by
              rw [norm_inv, div_eq_mul_inv]; ring
        _ ≤ (CA * 10) * ‖f x‖ := mul_le_mul_of_nonneg_right
              (mul_le_mul (hCA.2 θ hθ) hinv10 (norm_nonneg _) hCA.1) (norm_nonneg _)
        _ ≤ ‖10 * CA * ‖f x‖‖ := by
              rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCA.1) (norm_nonneg _))]
              linarith
  have hswap := integral_integral_swap hΦ_int
  have hinner : ∫ x in Sx, ∫ θ in Sθ, Φ θ x =
      -(2 * Real.pi * Complex.I) * ∫ x in (-1 : ℝ)..1, f x * (uPar x) ^ k := by
    have hrhs : ∫ x in Sx, ∫ θ in Sθ, Φ θ x =
        ∫ x in Sx, (-(2 * Real.pi * Complex.I)) * (f x * (uPar x) ^ k) := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      have hkern := circleIntegral_kernel k hx
      have hθ_eq : ∫ θ in Sθ, Φ θ x =
          f x * ∮ z in C((3 : ℂ), (3 : ℝ)), (2 * z * z ^ k) / (wPar x - z ^ 2) := by
        rw [circleIntegral_def_Icc, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun θ _ => ?_
        dsimp [Φ, A]
        simp only [div_eq_mul_inv]
        ring
      rw [hθ_eq, hkern]
      ring
    rw [hrhs, integral_const_mul, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [hcircle_eq, hswap, hinner] at hcircle0
  have hcoeff : -(2 * Real.pi * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact (mul_eq_zero.mp hcircle0).resolve_left hcoeff

private lemma integral_f_mul_real_pow {f : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Icc (-1 : ℝ) 1) volume)
    (hmom : ∀ n : ℕ, (∫ x in (-1 : ℝ)..1, f x * (x : ℂ) ^ n * ((x : ℂ) + Complex.I) ^ n) = 0)
    (k : ℕ) : (∫ x in (-1 : ℝ)..1, f x * (x : ℂ) ^ k) = 0 := by
  have hf_int := intervalIntegrable_f hf
  have hx_eq : ∀ x : ℝ, (x : ℂ) = (2 * Complex.I)⁻¹ * (1 - uPar x) := by
    intro x
    dsimp [uPar]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp
    ring
  have hpow : ∀ x : ℝ, f x * (x : ℂ) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        (((2 * Complex.I)⁻¹) ^ k * ((-1 : ℂ) ^ j * (Nat.choose k j : ℂ))) *
          (f x * (uPar x) ^ j) := by
    intro x
    rw [hx_eq x, mul_pow, sub_eq_add_neg, add_comm (1 : ℂ), add_pow]
    simp only [one_pow, mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_eq_neg_one_mul (uPar x), mul_pow]
    ring
  simp_rw [hpow]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_f_mul_uPar_pow hf hmom j, mul_zero]
  · intro j _
    exact (hf_int.mul_continuousOn ((continuous_uPar.pow j).continuousOn)).const_mul _

private lemma integral_f_mul_cont_eq_zero {f : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Icc (-1 : ℝ) 1) volume)
    (hmom : ∀ n : ℕ, (∫ x in (-1 : ℝ)..1, f x * (x : ℂ) ^ n * ((x : ℂ) + Complex.I) ^ n) = 0)
    (φ : ℝ → ℝ) (hφ : ContinuousOn φ (Set.Icc (-1 : ℝ) 1)) :
    (∫ x in Set.Icc (-1 : ℝ) 1, (φ x : ℂ) * f x) = 0 := by
  let s : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hpoly : ∀ P : Polynomial ℝ, (∫ x in s, ((P.eval x : ℝ) : ℂ) * f x) = 0 := by
    intro P
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hsum : ∀ x : ℝ, ((P.eval x : ℝ) : ℂ) * f x =
        ∑ k ∈ P.support, (P.coeff k : ℂ) * (f x * (x : ℂ) ^ k) := by
      intro x
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp_rw [hsum]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_eq_zero fun k _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_f_mul_real_pow hf hmom k, mul_zero]
    · intro k _
      exact ((intervalIntegrable_f hf).mul_continuousOn
        ((continuous_ofReal.comp continuous_id).pow k).continuousOn).const_mul _
  have : CompactSpace s := isCompact_iff_compactSpace.mp isCompact_Icc
  let φc : C(s, ℝ) := ⟨fun x => φ x.1, continuousOn_iff_continuous_domRestrict.mp hφ⟩
  let M : ℝ := ∫ x in s, ‖f x‖
  have hM_nonneg : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hbound : ∀ ε > 0, ‖∫ x in s, (φ x : ℂ) * f x‖ ≤ ε := by
    intro ε hε
    let δ : ℝ := ε / (M + 1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    have hmem_clo : φc ∈ ((polynomialFunctions s).topologicalClosure : Set C(s, ℝ)) := by
      rw [polynomialFunctions.topologicalClosure]
      trivial
    rw [Subalgebra.topologicalClosure_coe, Metric.mem_closure_iff] at hmem_clo
    obtain ⟨g, hg, hdist⟩ := hmem_clo δ hδ
    have hg' : g ∈ (polynomialFunctions s : Set C(s, ℝ)) := hg
    rw [polynomialFunctions_coe] at hg'
    obtain ⟨P, rfl⟩ := hg'
    have hpt_le : ∀ x ∈ s, |φ x - P.eval x| ≤ δ := by
      intro x hx
      have hsub : φ x - P.eval x = (φc - Polynomial.toContinuousMapOnAlgHom s P) ⟨x, hx⟩ := rfl
      rw [hsub, ← Real.norm_eq_abs]
      calc ‖(φc - Polynomial.toContinuousMapOnAlgHom s P) ⟨x, hx⟩‖
          ≤ ‖φc - Polynomial.toContinuousMapOnAlgHom s P‖ := ContinuousMap.norm_coe_le_norm _ _
        _ = dist φc (Polynomial.toContinuousMapOnAlgHom s P) := (dist_eq_norm _ _).symm
        _ ≤ δ := hdist.le
    have hint_φ : IntegrableOn (fun x => (φ x : ℂ) * f x) s volume := by
      obtain ⟨Cφ, hCφ⟩ := isCompact_Icc.bddAbove_image hφ.norm
      refine (hf.norm.const_mul (max 0 Cφ)).mono ?_ ?_
      · exact (continuous_ofReal.comp_continuousOn hφ).aestronglyMeasurable measurableSet_Icc
          |>.mul hf.aestronglyMeasurable
      · refine (ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_
        rw [norm_mul, Complex.norm_real]
        calc ‖φ x‖ * ‖f x‖
            ≤ max 0 Cφ * ‖f x‖ := mul_le_mul_of_nonneg_right
              ((hCφ ⟨x, hx, rfl⟩).trans (le_max_right _ _)) (norm_nonneg _)
          _ = ‖max 0 Cφ * ‖f x‖‖ :=
              (Real.norm_of_nonneg (mul_nonneg (le_max_left _ _) (norm_nonneg _))).symm
    have hint_P : IntegrableOn (fun x => ((P.eval x : ℝ) : ℂ) * f x) s volume := by
      dsimp only [s]
      exact hf.continuousOn_mul (continuous_ofReal.comp P.continuous).continuousOn isCompact_Icc
    have hdiff_eq : (∫ x in s, (φ x : ℂ) * f x) =
        ∫ x in s, ((φ x - P.eval x : ℝ) : ℂ) * f x := by
      have hsub_int : ∫ x in s, ((φ x : ℂ) * f x - ((P.eval x : ℝ) : ℂ) * f x) =
          (∫ x in s, (φ x : ℂ) * f x) - ∫ x in s, ((P.eval x : ℝ) : ℂ) * f x :=
        integral_sub hint_φ hint_P
      rw [hpoly P, sub_zero] at hsub_int
      rw [← hsub_int]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
      push_cast
      ring
    rw [hdiff_eq]
    have hnorm_le : ‖∫ x in s, ((φ x - P.eval x : ℝ) : ℂ) * f x‖ ≤
        ∫ x in s, δ * ‖f x‖ := by
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ (hf.norm.const_mul δ) ?_)
      · exact (hint_φ.sub hint_P).congr_fun
          (fun x _ => by simp [sub_mul]) measurableSet_Icc |>.norm
      · refine (ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hpt_le x hx) (norm_nonneg _)
    rw [integral_const_mul] at hnorm_le
    have hδM : δ * M ≤ ε := by
      dsimp [δ]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    exact hnorm_le.trans hδM
  have hle0 : ‖∫ x in s, (φ x : ℂ) * f x‖ ≤ 0 := by
    by_contra hlt
    push Not at hlt
    have := hbound (‖∫ x in s, (φ x : ℂ) * f x‖ / 2) (half_pos hlt)
    linarith
  exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))

theorem OMA.solution : type_of% @OMA.S_mo_425892.main := by
  intro f hf hmom
  let s : Set ℝ := Set.Icc (-1 : ℝ) 1
  refine ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero hf fun K hK => ?_
  let K' : Set ℝ := K ∩ s
  by_cases hK'_empty : K' = ∅
  · rw [Measure.restrict_restrict hK.measurableSet]
    have heq : K ∩ s = ∅ := hK'_empty
    rw [heq, setIntegral_empty]
  have hK'_ne : K'.Nonempty := Set.nonempty_iff_ne_empty.mpr hK'_empty
  have hK' : IsCompact K' := hK.inter_right isClosed_Icc
  let ψ : ℕ → ℝ → ℝ := fun n x => max 0 (1 - (n : ℝ) * Metric.infDist x K')
  have hψ_cont : ∀ n : ℕ, Continuous (ψ n) := fun n =>
    continuous_const.max (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt K')))
  have hψ_nonneg : ∀ n x, 0 ≤ ψ n x := fun n x => le_max_left _ _
  have hψ_le_one : ∀ n x, ψ n x ≤ 1 := by
    intro n x
    refine max_le (by norm_num) ?_
    have : 0 ≤ (n : ℝ) * Metric.infDist x K' := mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg
    linarith
  have hzero : ∀ n : ℕ, (∫ x in s, (ψ n x : ℂ) * f x) = 0 :=
    fun n => integral_f_mul_cont_eq_zero hf hmom (ψ n) (hψ_cont n).continuousOn
  have hmeas_n : ∀ n : ℕ, AEStronglyMeasurable (fun x => (ψ n x : ℂ) * f x) (volume.restrict s) :=
    fun n => ((continuous_ofReal.comp (hψ_cont n)).aestronglyMeasurable).mul hf.aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict s), ‖(ψ n x : ℂ) * f x‖ ≤ ‖f x‖ := by
    intro n
    refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hψ_nonneg n x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hψ_le_one n x)
  have hlim : ∀ᵐ x ∂(volume.restrict s),
      Tendsto (fun n : ℕ => (ψ n x : ℂ) * f x) atTop (𝓝 (K.indicator f x)) := by
    refine (ae_restrict_mem measurableSet_Icc).mono fun x hxs => ?_
    by_cases hxK : x ∈ K
    · have hxK' : x ∈ K' := ⟨hxK, hxs⟩
      have hdist0 : Metric.infDist x K' = 0 := Metric.infDist_zero_of_mem hxK'
      have hψ1 : ∀ n : ℕ, ψ n x = 1 := fun n => by simp [ψ, hdist0]
      simp_rw [hψ1, Complex.ofReal_one, one_mul, Set.indicator_of_mem hxK]
      exact tendsto_const_nhds
    · have hxK' : x ∉ K' := fun h => hxK h.1
      have hdist_pos : 0 < Metric.infDist x K' :=
        (hK'.isClosed.notMem_iff_infDist_pos hK'_ne).mp hxK'
      obtain ⟨N, hN⟩ := exists_nat_gt (Metric.infDist x K')⁻¹
      have hψ0 : ∀ n ≥ N, ψ n x = 0 := by
        intro n hn
        have hnR : (Metric.infDist x K')⁻¹ < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
        have h1le : 1 ≤ (n : ℝ) * Metric.infDist x K' := by
          rw [inv_lt_iff_one_lt_mul₀ hdist_pos] at hnR
          exact hnR.le
        exact max_eq_left (by linarith)
      rw [Set.indicator_of_notMem hxK]
      refine tendsto_const_nhds.congr' ?_
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      dsimp only
      rw [hψ0 n hn, Complex.ofReal_zero, zero_mul]
  have htend := tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) hmeas_n hf.norm hbound hlim
  simp_rw [hzero] at htend
  have h_eq0 : ∫ x in s, K.indicator f x = 0 := (tendsto_const_nhds_iff.mp htend).symm
  rw [setIntegral_indicator hK.measurableSet] at h_eq0
  rw [Measure.restrict_restrict hK.measurableSet, Set.inter_comm K s]
  exact h_eq0
