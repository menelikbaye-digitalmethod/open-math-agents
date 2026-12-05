import OMAStatements.S_mo_435305
import Mathlib

open Filter MeasureTheory Set OMA.S_mo_435305
open scoped Topology ContDiff

namespace OMA_mo_435305

noncomputable def χ (x : ℝ) : ℝ := Real.smoothTransition (4 * x)

theorem χ_contDiff : ContDiff ℝ ∞ χ :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

theorem χ_nonneg (x : ℝ) : 0 ≤ χ x := Real.smoothTransition.nonneg _
theorem χ_le_one (x : ℝ) : χ x ≤ 1 := Real.smoothTransition.le_one _
theorem χ_zero {x : ℝ} (hx : x ≤ 0) : χ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem χ_one {x : ℝ} (hx : 1 / 4 ≤ x) : χ x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem χ_hasDerivAt (x : ℝ) : HasDerivAt χ (deriv χ x) x :=
  (χ_contDiff.differentiable (by simp) x).hasDerivAt
theorem χ_deriv_cont : Continuous (deriv χ) := χ_contDiff.continuous_deriv (by simp)

noncomputable def uval (p : Plane) : ℝ := if 0 < p.2 then χ p.1 else 0
noncomputable def udx (p : Plane) : ℝ :=
  if 0 < p.2 ∧ p.1 ∈ Icc (-1 : ℝ) 1 then deriv χ p.1 else 0

theorem uval_meas : Measurable uval :=
  Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (χ_contDiff.continuous.measurable.comp measurable_fst) measurable_const

theorem udx_meas : Measurable udx :=
  Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurable_fst measurableSet_Icc))
    (χ_deriv_cont.measurable.comp measurable_fst) measurable_const

theorem uval_bdd (p : Plane) : ‖uval p‖ ≤ 1 := by
  unfold uval
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_nonneg (χ_nonneg _)]; exact χ_le_one _
  · simp

theorem udx_bdd : ∃ C, ∀ p, ‖udx p‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (χ_deriv_cont.continuousOn (s := Icc (-1 : ℝ) 1))
  refine ⟨max C 0, fun p => ?_⟩
  unfold udx
  split_ifs with h
  · exact (hC _ h.2).trans (le_max_left _ _)
  · simp

theorem slit_meas : MeasurableSet slitDisk := by
  have : slitDisk = {p : Plane | p.1 ^ 2 + p.2 ^ 2 < 1} ∩
      ({p : Plane | 0 ≤ p.1} ∩ {p | p.2 = 0})ᶜ := by
    ext p; simp [slitDisk, disk]
  rw [this]
  refine MeasurableSet.inter ?_ (MeasurableSet.compl (MeasurableSet.inter ?_ ?_))
  · exact measurableSet_lt (by fun_prop) measurable_const
  · exact measurableSet_le measurable_const measurable_fst
  · exact measurableSet_eq_fun measurable_snd measurable_const

theorem slit_sub (p : Plane) (hp : p ∈ slitDisk) : p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  obtain ⟨hd, -⟩ := hp
  simp only [disk, mem_ofPred_eq] at hd
  simp only [mem_prod, mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]

theorem slit_fin : volume slitDisk ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono (fun p hp => slit_sub p hp))
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp [Real.volume_Icc, ENNReal.mul_ne_top]

theorem out_disk {φ : Plane → ℝ} (h : tsupport φ ⊆ disk) {p : Plane} (hp : p ∉ disk)
    (e : Plane) : φ p = 0 ∧ directionalDerivative e φ p = 0 := by
  have hp' : p ∉ tsupport φ := fun h' => hp (h h')
  exact ⟨image_eq_zero_of_notMem_tsupport hp',
    by simp [directionalDerivative, fderiv_of_notMem_tsupport ℝ hp']⟩

theorem hasDerivAt_x {φ : Plane → ℝ} (hφ : Differentiable ℝ φ) (x y : ℝ) :
    HasDerivAt (fun t => φ (t, y)) (directionalDerivative (1, 0) φ (x, y)) x := by
  have h := (hφ (x, y)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  simpa [directionalDerivative, Function.comp_def] using h

theorem hasDerivAt_y {φ : Plane → ℝ} (hφ : Differentiable ℝ φ) (x y : ℝ) :
    HasDerivAt (fun t => φ (x, t)) (directionalDerivative (0, 1) φ (x, y)) y := by
  have h := (hφ (x, y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  simpa [directionalDerivative, Function.comp_def] using h

theorem dd_cont {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (e : Plane) :
    Continuous (directionalDerivative e φ) :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

theorem genY {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ disk) (x : ℝ) :
    ∫ y, uval (x, y) * directionalDerivative (0, 1) φ (x, y) = -(χ x * φ (x, 0)) := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have h1 : ∫ y, uval (x, y) * directionalDerivative (0, 1) φ (x, y) =
      ∫ y in Ioc 0 1, χ x * directionalDerivative (0, 1) φ (x, y) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (0 : ℝ) 1)]
    · apply setIntegral_congr_fun measurableSet_Ioc
      intro y hy
      simp [uval, hy.1]
    · intro y hy
      rcases le_or_gt y 0 with h | h
      · simp [uval, not_lt.mpr h]
      · have h2 : 1 < y := by
          simp only [mem_Ioc, not_and, not_le] at hy; exact hy h
        have : (x, y) ∉ disk := by
          simp only [disk, mem_ofPred_eq, not_lt]
          nlinarith [sq_nonneg x]
        simp [(out_disk hs this (0, 1)).2]
  have hc : Continuous fun y : ℝ => directionalDerivative (0, 1) φ (x, y) :=
    (dd_cont hφ _).comp (by fun_prop)
  rw [h1, ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_y hd x y)
      (hc.intervalIntegrable _ _)]
  have : (x, (1 : ℝ)) ∉ disk := by
    simp only [disk, mem_ofPred_eq, not_lt]; nlinarith [sq_nonneg x]
  rw [(out_disk hs this (0, 0)).1]
  ring

theorem genX {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ disk) (y : ℝ) :
    ∫ x, uval (x, y) * directionalDerivative (1, 0) φ (x, y) =
      -∫ x, udx (x, y) * φ (x, y) := by
  rcases le_or_gt y 0 with h | h
  · simp [uval, udx, not_lt.mpr h]
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have out : ∀ x, x ∉ Ioo (-1 : ℝ) 1 → (x, y) ∉ disk := by
    intro x hx
    simp only [disk, mem_ofPred_eq, not_lt]
    simp only [mem_Ioo, not_and_or, not_lt] at hx
    rcases hx with hx | hx <;> nlinarith [sq_nonneg y]
  have e1 : ∫ x, uval (x, y) * directionalDerivative (1, 0) φ (x, y) =
      ∫ x in (-1 : ℝ)..1, χ x * directionalDerivative (1, 0) φ (x, y) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simp [uval, h]
    · intro x hx
      simp [(out_disk hs (out x (fun h' => hx (Ioo_subset_Ioc_self h'))) (1, 0)).2]
  have e2 : ∫ x, udx (x, y) * φ (x, y) = ∫ x in (-1 : ℝ)..1, deriv χ x * φ (x, y) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · congr 1
      funext x
      by_cases hx : x ∈ Icc (-1 : ℝ) 1
      · simp [udx, h, hx]
      · have : x ∉ Ioo (-1 : ℝ) 1 := fun h' => hx (Ioo_subset_Icc_self h')
        simp [udx, hx, (out_disk hs (out x this) (0, 0)).1]
    · intro x hx
      simp [(out_disk hs (out x (fun h' => hx (Ioo_subset_Ioc_self h'))) (0, 0)).1]
  have hc : Continuous fun x : ℝ => directionalDerivative (1, 0) φ (x, y) :=
    (dd_cont hφ _).comp (by fun_prop)
  rw [e1, e2, intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => χ_hasDerivAt x)
    (fun x _ => hasDerivAt_x hd x y) (χ_deriv_cont.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  rw [(out_disk hs (out 1 (by simp)) (0, 0)).1, (out_disk hs (out (-1) (by simp)) (0, 0)).1]
  ring

theorem int1 {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (e : Plane) :
    Integrable (fun p => uval p * directionalDerivative e φ p) :=
  ((dd_cont hφ e).integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) e)).bdd_mul
    uval_meas.aestronglyMeasurable (Eventually.of_forall uval_bdd)

theorem int2 {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun p => udx p * φ p) := by
  obtain ⟨C, hC⟩ := udx_bdd
  exact (hφ.continuous.integrable_of_hasCompactSupport hc).bdd_mul
    udx_meas.aestronglyMeasurable (Eventually.of_forall hC)


theorem zero_off {φ : Plane → ℝ} (hs : tsupport φ ⊆ slitDisk) {p : Plane} (hp : p ∉ slitDisk)
    (e : Plane) : φ p = 0 ∧ directionalDerivative e φ p = 0 := by
  have hp' : p ∉ tsupport φ := fun h' => hp (hs h')
  exact ⟨image_eq_zero_of_notMem_tsupport hp',
    by simp [directionalDerivative, fderiv_of_notMem_tsupport ℝ hp']⟩

noncomputable def U : Sobolev slitDisk where
  value := uval
  dx := udx
  dy := fun _ => 0
  value_integrable := Measure.integrableOn_of_bounded (M := 1) slit_fin
    uval_meas.aestronglyMeasurable (Eventually.of_forall uval_bdd)
  dx_integrable := by
    obtain ⟨C, hC⟩ := udx_bdd
    exact Measure.integrableOn_of_bounded (M := C) slit_fin
      udx_meas.aestronglyMeasurable (Eventually.of_forall hC)
  dy_integrable := integrableOn_zero
  weak_x := by
    intro φ hφ hc hs
    have hsd : tsupport φ ⊆ disk := hs.trans (fun p hp => hp.1)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := fun p => uval p * directionalDerivative (1, 0) φ p)
        (fun p hp => by simp [(zero_off hs hp (1, 0)).2]),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := fun p => udx p * φ p) (fun p hp => by simp [(zero_off hs hp (1, 0)).1])]
    have i1 := int1 hφ hc (1, 0)
    have i2 := int2 hφ hc
    rw [Measure.volume_eq_prod] at i1 i2 ⊢
    rw [integral_prod_symm _ i1, integral_prod_symm _ i2, ← integral_neg]
    congr 1
    funext y
    exact genX hφ hsd y
  weak_y := by
    intro φ hφ hc hs
    have hsd : tsupport φ ⊆ disk := hs.trans (fun p hp => hp.1)
    simp only [zero_mul, integral_zero, neg_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := fun p => uval p * directionalDerivative (0, 1) φ p)
        (fun p hp => by simp [(zero_off hs hp (0, 1)).2])]
    have i1 := int1 hφ hc (0, 1)
    rw [Measure.volume_eq_prod] at i1 ⊢
    rw [integral_prod _ i1]
    have : ∀ x, ∫ y, uval (x, y) * directionalDerivative (0, 1) φ (x, y) = 0 := by
      intro x
      rw [genY hφ hsd x]
      rcases le_or_gt x 0 with h | h
      · simp [χ_zero h]
      · have : (x, (0 : ℝ)) ∉ slitDisk := fun h' => h'.2 ⟨h.le, rfl⟩
        simp [(zero_off hs this (0, 0)).1]
    simp [this]


noncomputable def α : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

noncomputable def γ (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨1 / (2 * ((n : ℝ) + 2)), 1 / ((n : ℝ) + 2), by positivity,
    one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩

noncomputable def φn (n : ℕ) (p : Plane) : ℝ := α p.1 * γ n p.2

def K : Set Plane := Metric.closedBall (1 / 2 : ℝ) (1 / 4) ×ˢ Metric.closedBall (0 : ℝ) (1 / 2)

theorem φn_out (n : ℕ) {p : Plane} (hp : p ∉ K) : φn n p = 0 := by
  simp only [K, mem_prod, not_and_or, Metric.mem_closedBall, not_le] at hp
  rcases hp with h | h
  · rw [φn, α.zero_of_le_dist, zero_mul]
    exact h.le
  · rw [φn, (γ n).zero_of_le_dist, mul_zero]
    have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith [n.cast_nonneg (α := ℝ)]
    exact this.trans h.le

theorem K_disk {p : Plane} (hp : p ∈ K) : p ∈ disk := by
  simp only [K, mem_prod, Metric.mem_closedBall, Real.dist_eq, abs_le] at hp
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  show p.1 ^ 2 + p.2 ^ 2 < 1
  nlinarith

theorem φn_tsupp (n : ℕ) : tsupport (φn n) ⊆ K :=
  closure_minimal (fun p hp => by_contra fun h => hp (φn_out n h))
    (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)

theorem φn_smooth (n : ℕ) : ContDiff ℝ ∞ (φn n) :=
  (α.contDiff.comp contDiff_fst).mul ((γ n).contDiff.comp contDiff_snd)

theorem φn_cs (n : ℕ) : HasCompactSupport (φn n) :=
  HasCompactSupport.intro ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    (fun p hp => φn_out n hp)

theorem φn_zero (n : ℕ) (x : ℝ) : φn n (x, 0) = α x := by
  rw [φn, (γ n).one_of_mem_closedBall (Metric.mem_closedBall_self (γ n).rIn_pos.le), mul_one]

theorem χα (x : ℝ) : χ x * α x = α x := by
  by_cases h : α x = 0
  · simp [h]
  · have hx : x ∈ Metric.ball (1 / 2 : ℝ) (1 / 4) := by
      rw [← show α.rOut = 1 / 4 from rfl, ← α.support_eq]; exact h
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    rw [χ_one (by linarith), one_mul]

theorem φn_le (n : ℕ) (p : Plane) : ‖φn n p‖ ≤ 1 := by
  rw [φn, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg α.nonneg (γ n).nonneg)]
  exact mul_le_one₀ α.le_one (γ n).nonneg (γ n).le_one

end OMA_mo_435305

open OMA_mo_435305 in
theorem OMA.solution : type_of% @OMA.S_mo_435305.main := by
  rintro ⟨E, c, -, hE⟩
  obtain ⟨hV, -⟩ := hE U
  have hG : Integrable (E U).dy := by
    have := (E U).dy_integrable
    rwa [IntegrableOn, Measure.restrict_univ] at this
  have hnull : ∀ᵐ p : Plane ∂volume, p.2 ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null (t := (univ : Set ℝ) ×ˢ ({0} : Set ℝ)) (fun p hp => by simpa using hp) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hVu : ∀ᵐ p ∂volume, p ∈ slitDisk → (E U).value p = U.value p :=
    (ae_restrict_iff' slit_meas).mp hV
  have key : ∀ n, ∫ p, (E U).dy p * φn n p = ∫ x, α x := by
    intro n
    have hw := (E U).weak_y (φn n) (φn_smooth n) (φn_cs n) (subset_univ _)
    simp only [Measure.restrict_univ] at hw
    have h1 : ∫ p, (E U).value p * directionalDerivative (0, 1) (φn n) p =
        ∫ p, uval p * directionalDerivative (0, 1) (φn n) p := by
      apply integral_congr_ae
      filter_upwards [hVu, hnull] with p hp1 hp2
      by_cases hs : p ∈ slitDisk
      · exact congrArg (· * directionalDerivative (0, 1) (φn n) p) (hp1 hs)
      · have hK : p ∉ K := fun hk => hs ⟨K_disk hk, fun h => hp2 h.2⟩
        have : p ∉ tsupport (φn n) := fun h => hK (φn_tsupp n h)
        simp [directionalDerivative, fderiv_of_notMem_tsupport ℝ this]
    have h2 : ∫ p, uval p * directionalDerivative (0, 1) (φn n) p = -∫ x, α x := by
      have i1 := int1 (φn_smooth n) (φn_cs n) (0, 1)
      rw [Measure.volume_eq_prod] at i1 ⊢
      rw [integral_prod _ i1, ← integral_neg]
      congr 1
      funext x
      rw [genY (φn_smooth n) ((φn_tsupp n).trans fun p hp => K_disk hp) x, φn_zero, χα]
    rw [h1, h2] at hw
    linarith
  have hlim : Tendsto (fun n => ∫ p, (E U).dy p * φn n p) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun p => ‖(E U).dy p‖)
      (F := fun n p => (E U).dy p * φn n p) (f := fun _ => (0 : ℝ))
      (fun n => hG.aestronglyMeasurable.mul (φn_smooth n).continuous.aestronglyMeasurable)
      hG.norm
      (fun n => Eventually.of_forall (fun p => by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (φn_le n p)))
      (by
        filter_upwards [hnull] with p hp
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (abs_pos.mpr hp)
        refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
        have hle : 1 / ((n : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          have : (N : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        have : γ n p.2 = 0 := (γ n).zero_of_le_dist (by
          rw [Real.dist_eq, sub_zero]; exact (hle.trans hN.le))
        simp [φn, this])
    simpa using this
  have h0 : ∫ x, α x = 0 :=
    tendsto_nhds_unique ((tendsto_const_nhds (x := ∫ x, α x)).congr (fun n => (key n).symm)) hlim
  exact (α.integral_pos (μ := volume)).ne' h0
