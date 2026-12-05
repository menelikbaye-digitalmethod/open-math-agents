import OMAStatements.S_mo_362911

namespace MO362911Proof

open MeasureTheory TopologicalSpace Filter
open scoped Topology ENNReal

open OMA.S_mo_362911

/-! ### Step 1: 1D `C¹` bump function `t ↦ (max 0 t)²` -/

private def bumpR (t : ℝ) : ℝ := (max 0 t) ^ 2

private def bumpR' (t : ℝ) : ℝ := 2 * max 0 t

private lemma hasDerivAt_bumpR (t : ℝ) : HasDerivAt bumpR (bumpR' t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hEq : bumpR =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds ht] with s hs
      simp [bumpR, max_eq_left hs.le]
    simpa [bumpR', max_eq_left ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEq
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : bumpR' 0 = 0 := by simp [bumpR']
    rw [h0]
    refine squeeze_zero_norm (a := fun s : ℝ => ‖s‖) (fun s => ?_) ?_
    · simp only [bumpR, zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_zero, smul_eq_mul, norm_mul, norm_inv, norm_pow]
      by_cases hs : s = 0
      · simp [hs]
      · have hle : ‖max 0 s‖ ≤ ‖s‖ := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 s)]
          exact max_le (abs_nonneg s) (le_abs_self s)
        have hsq : ‖max 0 s‖ ^ 2 ≤ ‖s‖ ^ 2 := by nlinarith [norm_nonneg (max 0 s)]
        have hpos : 0 < ‖s‖ := norm_pos_iff.mpr hs
        calc ‖s‖⁻¹ * ‖max 0 s‖ ^ 2 ≤ ‖s‖⁻¹ * ‖s‖ ^ 2 := by gcongr
          _ = ‖s‖ := by field_simp
    · simpa using (continuous_norm.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · have hEq : bumpR =ᶠ[𝓝 t] fun s => s ^ 2 := by
      filter_upwards [lt_mem_nhds ht] with s hs
      simp [bumpR, max_eq_right hs.le]
    simpa [bumpR', max_eq_right ht.le] using (hasDerivAt_pow 2 t).congr_of_eventuallyEq hEq

private lemma contDiff_bumpR : ContDiff ℝ 1 bumpR := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_bumpR t).differentiableAt, ?_⟩
  have hderiv : deriv bumpR = bumpR' := funext fun t => (hasDerivAt_bumpR t).deriv
  rw [hderiv]
  exact continuous_const.mul (continuous_const.max continuous_id)

/-! ### Step 2: Pairwise disjoint balls `B n ⊂ D`, locally finite in `D` -/

private noncomputable def cBall (n : ℕ) : ℂ := ((1 - (1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ)

private noncomputable def rBall (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 3)

private def B (n : ℕ) : Set ℂ := Metric.ball (cBall n) (rBall n)

private lemma rBall_pos (n : ℕ) : 0 < rBall n := by
  unfold rBall
  positivity

private lemma norm_cBall (n : ℕ) : ‖cBall n‖ = 1 - (1 / 2 : ℝ) ^ (n + 1) := by
  rw [cBall, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  have h : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_succ (Nat.zero_le n))
  linarith

private lemma ball_subset_D (n : ℕ) : B n ⊆ D := by
  intro z hz
  rw [B, Metric.mem_ball, dist_eq_norm] at hz
  rw [D, Metric.mem_ball, dist_zero_right]
  have htri : ‖z‖ ≤ ‖z - cBall n‖ + ‖cBall n‖ := by
    simpa [sub_add_cancel] using norm_add_le (z - cBall n) (cBall n)
  have hr : rBall n = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
    unfold rBall
    ring
  have hp : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
  rw [norm_cBall] at htri
  linarith

private lemma ball_disjoint {m n : ℕ} (hmn : m ≠ n) : Disjoint (B m) (B n) := by
  suffices hlt : ∀ {a b : ℕ}, a < b → Disjoint (B a) (B b) by
    rcases lt_or_gt_of_ne hmn with h | h
    · exact hlt h
    · exact (hlt h).symm
  intro a b hab
  rw [Set.disjoint_left]
  intro z hza hzb
  rw [B, Metric.mem_ball, dist_eq_norm] at hza hzb
  have hdist : ‖cBall b - cBall a‖ ≤ ‖z - cBall a‖ + ‖z - cBall b‖ := by
    have h1 : cBall b - cBall a = (z - cBall a) - (z - cBall b) := by ring
    rw [h1]
    exact norm_sub_le (z - cBall a) (z - cBall b)
  have hc : ‖cBall b - cBall a‖ = (1 / 2 : ℝ) ^ (a + 1) - (1 / 2 : ℝ) ^ (b + 1) := by
    have hsub : cBall b - cBall a = (((1 / 2 : ℝ) ^ (a + 1) - (1 / 2 : ℝ) ^ (b + 1) : ℝ) : ℂ) := by
      unfold cBall
      push_cast
      ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    have hpow : (1 / 2 : ℝ) ^ (b + 1) ≤ (1 / 2 : ℝ) ^ (a + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_succ hab.le)
    linarith
  have hle : (1 / 2 : ℝ) ^ (b + 3) ≤ (1 / 2 : ℝ) ^ (a + 4) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have h4a : (1 / 2 : ℝ) ^ (a + 1) = 4 * rBall a := by unfold rBall; ring
  have h4b : (1 / 2 : ℝ) ^ (b + 1) = 4 * rBall b := by unfold rBall; ring
  have h2r : 2 * rBall b ≤ rBall a := by
    have hrb : rBall b = (1 / 2 : ℝ) ^ (b + 3) := rfl
    have hra : (1 / 2 : ℝ) ^ (a + 4) = (1 / 2 : ℝ) * rBall a := by unfold rBall; ring
    linarith
  have hpos : 0 < rBall b := rBall_pos b
  linarith

private lemma local_finite_balls {z : ℂ} (hz : z ∈ D) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ w ∈ Metric.ball z δ, ∀ n ≥ N, w ∉ B n := by
  rw [D, Metric.mem_ball, dist_zero_right] at hz
  let δ : ℝ := (1 - ‖z‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have htend : Tendsto (fun n : ℕ => 5 * rBall n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have h2 : Tendsto (fun n : ℕ => (5 / 8 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using h1.const_mul (5 / 8 : ℝ)
    refine h2.congr fun n => ?_
    unfold rBall
    ring
  obtain ⟨N, hN⟩ := (tendsto_order.mp htend).2 δ hδ |>.exists_forall_of_atTop
  refine ⟨N, δ, hδ, fun w hw n hn hwB => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw
  rw [B, Metric.mem_ball, dist_eq_norm] at hwB
  have hw_norm : ‖w‖ < 1 - δ := by
    have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
      simpa [sub_add_cancel] using norm_add_le (w - z) z
    dsimp [δ] at hw ⊢
    linarith
  have hcb : ‖cBall n‖ - ‖w‖ ≤ ‖w - cBall n‖ := by
    have := norm_sub_norm_le (cBall n) w
    rw [norm_sub_rev] at this
    exact this
  have hrn : 5 * rBall n < δ := hN n hn
  have h4n : (1 / 2 : ℝ) ^ (n + 1) = 4 * rBall n := by unfold rBall; ring
  rw [norm_cBall] at hcb
  linarith

/-! ### Step 3: Scaled 2D bumps `φOf c r`, exact Wirtinger derivatives, and scaling -/

private noncomputable def hRad (c : ℂ) (r : ℝ) (z : ℂ) : ℝ := 1 - ‖z - c‖ ^ 2 / r ^ 2

private noncomputable def φOf (c : ℂ) (r : ℝ) (z : ℂ) : ℂ := (bumpR (hRad c r z) : ℂ)

private noncomputable def φ (n : ℕ) : ℂ → ℂ := φOf (cBall n) (rBall n)

private noncomputable def φBase : ℂ → ℂ := φOf 0 1

private lemma contDiff_φOf (c : ℂ) (r : ℝ) : ContDiff ℝ 1 (φOf c r) := by
  have h1 : ContDiff ℝ 1 (hRad c r) :=
    contDiff_const.sub (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const (r ^ 2))
  exact Complex.ofRealCLM.contDiff.comp (contDiff_bumpR.comp h1)

private lemma φOf_eq_zero_of_not_mem (c : ℂ) {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∉ Metric.ball c r) : φOf c r z = 0 := by
  rw [Metric.mem_ball, dist_eq_norm, not_lt] at hz
  have hle : hRad c r z ≤ 0 := by
    unfold hRad
    have hsq : r ^ 2 ≤ ‖z - c‖ ^ 2 := by nlinarith
    have hdiv : 1 ≤ ‖z - c‖ ^ 2 / r ^ 2 := (one_le_div (by positivity)).mpr hsq
    linarith
  simp [φOf, bumpR, max_eq_left hle]

private lemma norm_φOf_le_one (c : ℂ) (r : ℝ) (z : ℂ) : ‖φOf c r z‖ ≤ 1 := by
  rw [φOf, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : hRad c r z ≤ 1 := by
    unfold hRad
    have : 0 ≤ ‖z - c‖ ^ 2 / r ^ 2 := by positivity
    linarith
  have h2 : max 0 (hRad c r z) ≤ 1 := max_le (by norm_num) h1
  have h3 : 0 ≤ max 0 (hRad c r z) := le_max_left 0 _
  unfold bumpR
  nlinarith

private lemma hasFDerivAt_φOf (c : ℂ) (r : ℝ) (z : ℂ) :
    HasFDerivAt (φOf c r)
      (Complex.ofRealCLM.comp
        ((bumpR' (hRad c r z)) •
          (-((r ^ 2)⁻¹ • ((2 : ℕ) • (innerSL ℝ (z - c)).comp (ContinuousLinearMap.id ℝ ℂ)))))) z := by
  have hsub : HasFDerivAt (fun w : ℂ => w - c) (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).sub_const c
  have hnsq : HasFDerivAt (fun w : ℂ => ‖w - c‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ (z - c)).comp (ContinuousLinearMap.id ℝ ℂ)) z :=
    hsub.norm_sq
  have hdiv : HasFDerivAt (fun w : ℂ => ‖w - c‖ ^ 2 / r ^ 2)
      ((r ^ 2)⁻¹ • ((2 : ℕ) • (innerSL ℝ (z - c)).comp (ContinuousLinearMap.id ℝ ℂ))) z := by
    simpa only [div_eq_inv_mul] using hnsq.const_mul (r ^ 2)⁻¹
  have hrad : HasFDerivAt (hRad c r)
      (-((r ^ 2)⁻¹ • ((2 : ℕ) • (innerSL ℝ (z - c)).comp (ContinuousLinearMap.id ℝ ℂ)))) z := by
    have h1 := (hasFDerivAt_const (1 : ℝ) z).sub hdiv
    rw [zero_sub] at h1
    exact h1
  have hcomp : HasFDerivAt (fun w => bumpR (hRad c r w))
      ((bumpR' (hRad c r z)) •
        (-((r ^ 2)⁻¹ • ((2 : ℕ) • (innerSL ℝ (z - c)).comp (ContinuousLinearMap.id ℝ ℂ))))) z :=
    (hasDerivAt_bumpR (hRad c r z)).comp_hasFDerivAt z hrad
  exact Complex.ofRealCLM.hasFDerivAt.comp z hcomp

private lemma fderiv_φOf_apply (c : ℂ) (r : ℝ) (z v : ℂ) :
    fderiv ℝ (φOf c r) z v =
      ((bumpR' (hRad c r z) * -((r ^ 2)⁻¹ * (2 * inner ℝ (z - c) v)) : ℝ) : ℂ) := by
  rw [(hasFDerivAt_φOf c r z).fderiv]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    FunLike.coe_neg, Pi.neg_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]

private lemma wirtingerDel_φOf (c : ℂ) (r : ℝ) (z : ℂ) :
    wirtingerDel (φOf c r) z =
      ((-(bumpR' (hRad c r z) / r ^ 2) : ℝ) : ℂ) * starRingEnd ℂ (z - c) := by
  have h1 : inner ℝ (z - c) (1 : ℂ) = (z - c).re := by simp [Complex.inner]
  have hI : inner ℝ (z - c) Complex.I = (z - c).im := by simp [Complex.inner]; ring
  have hconj : starRingEnd ℂ (z - c) = ((z - c).re : ℂ) - ((z - c).im : ℂ) * Complex.I := by
    apply Complex.ext
    · simp
    · simp; ring
  unfold wirtingerDel
  rw [fderiv_φOf_apply, fderiv_φOf_apply, h1, hI, hconj]
  push_cast
  rw [div_eq_mul_inv]
  ring

private lemma wirtingerDelBar_φOf (c : ℂ) (r : ℝ) (z : ℂ) :
    wirtingerDelBar (φOf c r) z =
      ((-(bumpR' (hRad c r z) / r ^ 2) : ℝ) : ℂ) * (z - c) := by
  have h1 : inner ℝ (z - c) (1 : ℂ) = (z - c).re := by simp [Complex.inner]
  have hI : inner ℝ (z - c) Complex.I = (z - c).im := by simp [Complex.inner]; ring
  have hzc : z - c = ((z - c).re : ℂ) + ((z - c).im : ℂ) * Complex.I :=
    (Complex.re_add_im (z - c)).symm
  unfold wirtingerDelBar
  rw [fderiv_φOf_apply, fderiv_φOf_apply, h1, hI]
  conv_rhs => rw [hzc]
  push_cast
  rw [div_eq_mul_inv]
  ring

private lemma norm_wirtingerDelBar_φOf (c : ℂ) (r : ℝ) (z : ℂ) :
    ‖wirtingerDelBar (φOf c r) z‖ = ‖wirtingerDel (φOf c r) z‖ := by
  rw [wirtingerDelBar_φOf, wirtingerDel_φOf, norm_mul, norm_mul, Complex.norm_conj]

private lemma wirtingerDel_φOf_eq_zero_of_not_mem (c : ℂ) {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∉ Metric.ball c r) : wirtingerDel (φOf c r) z = 0 := by
  rw [Metric.mem_ball, dist_eq_norm, not_lt] at hz
  have hle : hRad c r z ≤ 0 := by
    unfold hRad
    have hsq : r ^ 2 ≤ ‖z - c‖ ^ 2 := by nlinarith
    have hdiv : 1 ≤ ‖z - c‖ ^ 2 / r ^ 2 := (one_le_div (by positivity)).mpr hsq
    linarith
  rw [wirtingerDel_φOf]
  simp [bumpR', max_eq_left hle]

private lemma wirtingerDelBar_φOf_eq_zero_of_not_mem (c : ℂ) {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∉ Metric.ball c r) : wirtingerDelBar (φOf c r) z = 0 := by
  rw [← norm_eq_zero, norm_wirtingerDelBar_φOf, wirtingerDel_φOf_eq_zero_of_not_mem c hr hz,
    norm_zero]

private lemma continuous_wirtingerDel_φOf (c : ℂ) (r : ℝ) :
    Continuous (wirtingerDel (φOf c r)) := by
  have hEq : wirtingerDel (φOf c r) = fun z =>
      ((-(bumpR' (hRad c r z) / r ^ 2) : ℝ) : ℂ) * starRingEnd ℂ (z - c) :=
    funext (wirtingerDel_φOf c r)
  rw [hEq]
  have hrad : Continuous (hRad c r) :=
    continuous_const.sub (((continuous_id.sub continuous_const).norm.pow 2).div_const (r ^ 2))
  have hb' : Continuous bumpR' := continuous_const.mul (continuous_const.max continuous_id)
  exact (Complex.continuous_ofReal.comp ((hb'.comp hrad).div_const (r ^ 2)).neg).mul
    (Complex.continuous_conj.comp (continuous_id.sub continuous_const))

private lemma continuous_wirtingerDel_φBase : Continuous (wirtingerDel φBase) :=
  continuous_wirtingerDel_φOf 0 1

private lemma continuous_wirtingerDel_φ (n : ℕ) : Continuous (wirtingerDel (φ n)) :=
  continuous_wirtingerDel_φOf (cBall n) (rBall n)

private lemma norm_wirtingerDel_φOf_scale (c : ℂ) {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ‖wirtingerDel (φOf c r) (c + r • w)‖ = r⁻¹ * ‖wirtingerDel φBase w‖ := by
  have hrad : hRad c r (c + r • w) = hRad 0 1 w := by
    unfold hRad
    simp only [add_sub_cancel_left, sub_zero, one_pow, div_one, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, mul_pow]
    field_simp
  rw [wirtingerDel_φOf, φBase, wirtingerDel_φOf, hrad]
  simp only [add_sub_cancel_left, sub_zero, one_pow, div_one, norm_mul, Complex.norm_real,
    Complex.norm_conj, Real.norm_eq_abs, abs_neg, abs_div, abs_pow, abs_of_pos hr,
    norm_smul]
  field_simp

/-! ### Step 4: Scale-invariance of the `L²` gradient energy `Istar` and normalized bumps `ψ n` -/

private noncomputable def Istar : ℝ≥0∞ :=
  ∫⁻ w : ℂ, ‖wirtingerDel φBase w‖ₑ ^ 2 ∂volume

private lemma continuous_enorm_sq_of_continuous {g : ℂ → ℂ} (hg : Continuous g) :
    Continuous fun w : ℂ => ‖g w‖ₑ ^ 2 := by
  have hEq : (fun w : ℂ => ‖g w‖ₑ ^ 2) = fun w => ((‖g w‖₊ ^ 2 : NNReal) : ℝ≥0∞) := by
    ext w
    simp [enorm_eq_nnnorm]
  rw [hEq]
  exact ENNReal.continuous_coe.comp ((continuous_nnnorm.comp hg).pow 2)

private lemma Istar_pos : 0 < Istar := by
  unfold Istar
  have hcont : Continuous fun w : ℂ => ‖wirtingerDel φBase w‖ₑ ^ 2 :=
    continuous_enorm_sq_of_continuous (continuous_wirtingerDel_φOf 0 1)
  rw [lintegral_pos_iff_support hcont.measurable]
  have hopen : IsOpen (Function.support fun w : ℂ => ‖wirtingerDel φBase w‖ₑ ^ 2) :=
    isOpen_ne_fun hcont continuous_const
  refine hopen.measure_pos volume ⟨(1 / 2 : ℂ), ?_⟩
  rw [Function.mem_support, ne_eq, pow_eq_zero_iff (by norm_num), enorm_eq_zero,
    φBase, wirtingerDel_φOf]
  have hnorm : ‖(1 / 2 : ℂ) - 0‖ = (1 / 2 : ℝ) := by norm_num
  have hrad : hRad 0 1 (1 / 2 : ℂ) = 3 / 4 := by
    unfold hRad
    rw [hnorm]
    norm_num
  rw [hrad]
  have hb : bumpR' (3 / 4 : ℝ) = 3 / 2 := by
    unfold bumpR'
    rw [max_eq_right (by norm_num)]
    norm_num
  rw [hb]
  norm_num

private lemma Istar_ne_top : Istar ≠ ⊤ := by
  have hle : Istar ≤ ∫⁻ w : ℂ, D.indicator (fun _ => (4 : ℝ≥0∞)) w ∂volume := by
    refine lintegral_mono fun w => ?_
    by_cases hw : w ∈ D
    · rw [Set.indicator_of_mem hw]
      rw [D, Metric.mem_ball, dist_zero_right] at hw
      have hbd : ‖wirtingerDel φBase w‖ ≤ 2 := by
        rw [φBase, wirtingerDel_φOf, norm_mul, Complex.norm_real, Complex.norm_conj,
          sub_zero, one_pow, div_one, Real.norm_eq_abs, abs_neg]
        have hr1 : hRad 0 1 w ≤ 1 := by
          unfold hRad
          have : 0 ≤ ‖w - 0‖ ^ 2 / (1 : ℝ) ^ 2 := by positivity
          linarith
        have hb0 : 0 ≤ bumpR' (hRad 0 1 w) := by
          unfold bumpR'
          have := le_max_left (0 : ℝ) (hRad 0 1 w)
          linarith
        have hb2 : bumpR' (hRad 0 1 w) ≤ 2 := by
          unfold bumpR'
          have := max_le (by norm_num : (0 : ℝ) ≤ 1) hr1
          linarith
        rw [abs_of_nonneg hb0]
        nlinarith [norm_nonneg w]
      have hen : ‖wirtingerDel φBase w‖ₑ ≤ (2 : ℝ≥0∞) := by
        rw [← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal hbd).trans (by norm_num)
      calc ‖wirtingerDel φBase w‖ₑ ^ 2 ≤ (2 : ℝ≥0∞) ^ 2 := by gcongr
        _ = 4 := by norm_num
    · rw [Set.indicator_of_notMem hw]
      have hz : wirtingerDel φBase w = 0 :=
        wirtingerDel_φOf_eq_zero_of_not_mem 0 zero_lt_one hw
      simp [hz]
  have hfin : ∫⁻ w : ℂ, D.indicator (fun _ => (4 : ℝ≥0∞)) w ∂volume < ⊤ := by
    rw [lintegral_indicator measurableSet_ball, lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top (by norm_num) measure_ball_lt_top
  exact (hle.trans_lt hfin).ne

private lemma map_smul_volume {r : ℝ} (hr : 0 < r) :
    Measure.map (fun w : ℂ => r • w) (volume : Measure ℂ) =
      ENNReal.ofReal ((r ^ 2)⁻¹) • (volume : Measure ℂ) := by
  ext s hs
  rw [Measure.map_apply (continuous_const_smul r).measurable hs,
    Measure.addHaar_preimage_smul volume hr.ne' s, Complex.finrank_real_complex,
    abs_of_pos (by positivity), Measure.smul_apply, smul_eq_mul]

private lemma lintegral_wirtingerDel_φ (n : ℕ) :
    ∫⁻ z, ‖wirtingerDel (φ n) z‖ₑ ^ 2 ∂μ = Istar := by
  have hsupp : Function.support (fun z => ‖wirtingerDel (φ n) z‖ₑ ^ 2) ⊆ D := by
    intro z hz
    rw [Function.mem_support, ne_eq, pow_eq_zero_iff (by norm_num), enorm_eq_zero] at hz
    have hmem : z ∈ B n := by
      by_contra hnot
      exact hz (wirtingerDel_φOf_eq_zero_of_not_mem (cBall n) (rBall_pos n) hnot)
    exact ball_subset_D n hmem
  have hres : ∫⁻ z, ‖wirtingerDel (φ n) z‖ₑ ^ 2 ∂μ =
      ∫⁻ z, ‖wirtingerDel (φ n) z‖ₑ ^ 2 ∂volume := by
    rw [μ, ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ D
    · simp [hz]
    · rw [Set.indicator_of_notMem hz]
      have hnot : z ∉ Function.support (fun z => ‖wirtingerDel (φ n) z‖ₑ ^ 2) :=
        fun h => hz (hsupp h)
      have hz0 : ‖wirtingerDel (φ n) z‖ₑ ^ 2 = 0 := by
        simpa [Function.mem_support] using hnot
      exact hz0.symm
  rw [hres]
  set r : ℝ := rBall n
  have hr : 0 < r := rBall_pos n
  have htrans : ∫⁻ z, ‖wirtingerDel (φ n) z‖ₑ ^ 2 ∂volume =
      ∫⁻ x, ‖wirtingerDel (φ n) (cBall n + x)‖ₑ ^ 2 ∂volume :=
    (lintegral_add_left_eq_self (fun z => ‖wirtingerDel (φ n) z‖ₑ ^ 2) (cBall n)).symm
  rw [htrans]
  have hmeas : Measurable fun x : ℂ => ‖wirtingerDel (φ n) (cBall n + x)‖ₑ ^ 2 :=
    (continuous_enorm_sq_of_continuous
      ((continuous_wirtingerDel_φOf (cBall n) r).comp
        (continuous_const.add continuous_id))).measurable
  have hmap : ∫⁻ w : ℂ, ‖wirtingerDel (φ n) (cBall n + r • w)‖ₑ ^ 2 ∂volume =
      ENNReal.ofReal ((r ^ 2)⁻¹) * ∫⁻ x : ℂ, ‖wirtingerDel (φ n) (cBall n + x)‖ₑ ^ 2 ∂volume := by
    have h1 := lintegral_map hmeas (continuous_const_smul r).measurable (μ := (volume : Measure ℂ))
    rw [map_smul_volume hr, lintegral_smul_measure, smul_eq_mul] at h1
    exact h1.symm
  have hscale : ∫⁻ w : ℂ, ‖wirtingerDel (φ n) (cBall n + r • w)‖ₑ ^ 2 ∂volume =
      ENNReal.ofReal ((r ^ 2)⁻¹) * Istar := by
    unfold Istar
    rw [← lintegral_const_mul _
      (continuous_enorm_sq_of_continuous continuous_wirtingerDel_φBase).measurable]
    refine lintegral_congr fun w => ?_
    rw [← ofReal_norm, ← ofReal_norm, φ, norm_wirtingerDel_φOf_scale (cBall n) hr w,
      ENNReal.ofReal_mul (by positivity), mul_pow, ← ENNReal.ofReal_pow (by positivity), inv_pow]
  have hmul := hmap.symm.trans hscale
  have hne0 : ENNReal.ofReal ((r ^ 2)⁻¹) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  exact (ENNReal.mul_right_inj hne0 ENNReal.ofReal_ne_top).mp hmul

private noncomputable def cNorm : ℝ := (Real.sqrt Istar.toReal)⁻¹

private noncomputable def ψ (n : ℕ) (z : ℂ) : ℂ := (cNorm : ℂ) * φ n z

private lemma cNorm_pos : 0 < cNorm := by
  unfold cNorm
  have hpos : 0 < Istar.toReal := ENNReal.toReal_pos Istar_pos.ne' Istar_ne_top
  positivity

private lemma contDiff_ψ (n : ℕ) : ContDiff ℝ 1 (ψ n) :=
  contDiff_const.mul (contDiff_φOf (cBall n) (rBall n))

private lemma ψ_eq_zero_of_not_mem (n : ℕ) {z : ℂ} (hz : z ∉ B n) : ψ n z = 0 := by
  simp [ψ, φ, φOf_eq_zero_of_not_mem (cBall n) (rBall_pos n) hz]

private lemma wirtingerDel_const_mul (a : ℂ) {v : ℂ → ℂ} {z : ℂ} (hv : DifferentiableAt ℝ v z) :
    wirtingerDel (fun w => a * v w) z = a * wirtingerDel v z := by
  have hf : fderiv ℝ (fun w => a * v w) z = a • fderiv ℝ v z :=
    (hv.hasFDerivAt.const_mul a).fderiv
  unfold wirtingerDel
  rw [hf]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma wirtingerDelBar_const_mul (a : ℂ) {v : ℂ → ℂ} {z : ℂ} (hv : DifferentiableAt ℝ v z) :
    wirtingerDelBar (fun w => a * v w) z = a * wirtingerDelBar v z := by
  have hf : fderiv ℝ (fun w => a * v w) z = a • fderiv ℝ v z :=
    (hv.hasFDerivAt.const_mul a).fderiv
  unfold wirtingerDelBar
  rw [hf]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma wirtingerDel_ψ (n : ℕ) (z : ℂ) :
    wirtingerDel (ψ n) z = (cNorm : ℂ) * wirtingerDel (φ n) z :=
  wirtingerDel_const_mul (cNorm : ℂ) ((contDiff_φOf (cBall n) (rBall n)).differentiable one_ne_zero z)

private lemma wirtingerDelBar_ψ (n : ℕ) (z : ℂ) :
    wirtingerDelBar (ψ n) z = (cNorm : ℂ) * wirtingerDelBar (φ n) z :=
  wirtingerDelBar_const_mul (cNorm : ℂ)
    ((contDiff_φOf (cBall n) (rBall n)).differentiable one_ne_zero z)

private lemma norm_wirtingerDelBar_ψ (n : ℕ) (z : ℂ) :
    ‖wirtingerDelBar (ψ n) z‖ = ‖wirtingerDel (ψ n) z‖ := by
  rw [wirtingerDelBar_ψ, wirtingerDel_ψ, norm_mul, norm_mul, φ, norm_wirtingerDelBar_φOf]

private lemma wirtingerDel_ψ_eq_zero_of_not_mem (n : ℕ) {z : ℂ} (hz : z ∉ B n) :
    wirtingerDel (ψ n) z = 0 := by
  rw [wirtingerDel_ψ, φ, wirtingerDel_φOf_eq_zero_of_not_mem (cBall n) (rBall_pos n) hz, mul_zero]

private lemma wirtingerDelBar_ψ_eq_zero_of_not_mem (n : ℕ) {z : ℂ} (hz : z ∉ B n) :
    wirtingerDelBar (ψ n) z = 0 := by
  rw [← norm_eq_zero, norm_wirtingerDelBar_ψ, wirtingerDel_ψ_eq_zero_of_not_mem n hz, norm_zero]

private lemma lintegral_wirtingerDel_ψ (n : ℕ) :
    ∫⁻ z, ‖wirtingerDel (ψ n) z‖ₑ ^ 2 ∂μ = 1 := by
  have hEq : (fun z => ‖wirtingerDel (ψ n) z‖ₑ ^ 2) =
      fun z => ENNReal.ofReal (cNorm ^ 2) * ‖wirtingerDel (φ n) z‖ₑ ^ 2 := by
    ext z
    rw [wirtingerDel_ψ, enorm_mul, mul_pow, ← ofReal_norm, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos cNorm_pos, ← ENNReal.ofReal_pow cNorm_pos.le]
  rw [hEq, lintegral_const_mul _
    (continuous_enorm_sq_of_continuous (continuous_wirtingerDel_φ n)).measurable,
    lintegral_wirtingerDel_φ n]
  have hpos : 0 < Istar.toReal := ENNReal.toReal_pos Istar_pos.ne' Istar_ne_top
  have hsq : cNorm ^ 2 = Istar.toReal⁻¹ := by
    unfold cNorm
    rw [inv_pow, Real.sq_sqrt hpos.le]
  have hI : Istar = ENNReal.ofReal Istar.toReal := (ENNReal.ofReal_toReal Istar_ne_top).symm
  rw [hsq]
  nth_rw 2 [hI]
  rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

private noncomputable def Cbound : ℝ≥0∞ := ENNReal.ofReal (cNorm ^ 2) * volume D

private lemma Cbound_ne_top : Cbound ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne

private lemma lintegral_ψ_le (n : ℕ) : ∫⁻ z, ‖ψ n z‖ₑ ^ 2 ∂μ ≤ Cbound := by
  calc ∫⁻ z, ‖ψ n z‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ _z, ENNReal.ofReal (cNorm ^ 2) ∂μ := by
        refine lintegral_mono fun z => ?_
        rw [ψ, enorm_mul, mul_pow, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos cNorm_pos, ← ENNReal.ofReal_pow cNorm_pos.le]
        have h1 : ‖φ n z‖ₑ ≤ 1 := by
          rw [← ofReal_norm]
          exact (ENNReal.ofReal_le_ofReal (norm_φOf_le_one (cBall n) (rBall n) z)).trans
            (by norm_num)
        calc ENNReal.ofReal (cNorm ^ 2) * ‖φ n z‖ₑ ^ 2
            ≤ ENNReal.ofReal (cNorm ^ 2) * 1 ^ 2 := by gcongr
          _ = ENNReal.ofReal (cNorm ^ 2) := by simp
    _ = Cbound := by
        rw [lintegral_const, μ, Measure.restrict_apply_univ, Cbound]

/-! ### Step 5: Disjoint-support `tsum` helpers -/

private lemma tsum_enorm_sq_disjoint {ι : Type*} {enc : ι → ℕ} (henc : Function.Injective enc)
    (F : ι → ℂ → ℂ) (hsupp : ∀ i z, z ∉ B (enc i) → F i z = 0) (z : ℂ) :
    ‖∑' i, F i z‖ₑ ^ 2 = ∑' i, ‖F i z‖ₑ ^ 2 := by
  by_cases h : ∃ k : ι, z ∈ B (enc k)
  · rcases h with ⟨k, hk⟩
    have h0 : ∀ i, i ≠ k → F i z = 0 := fun i hik =>
      hsupp i z (Set.disjoint_right.mp (ball_disjoint (henc.ne hik)) hk)
    rw [tsum_eq_single k h0, tsum_eq_single k (fun i hik => by simp [h0 i hik])]
  · push Not at h
    have h0 : ∀ i, F i z = 0 := fun i => hsupp i z (h i)
    simp [h0]

private lemma norm_tsum_congr_disjoint {ι : Type*} {enc : ι → ℕ} (henc : Function.Injective enc)
    (F₁ F₂ : ι → ℂ → ℂ) (hsupp₁ : ∀ i z, z ∉ B (enc i) → F₁ i z = 0)
    (hsupp₂ : ∀ i z, z ∉ B (enc i) → F₂ i z = 0)
    (hnorm : ∀ i z, ‖F₁ i z‖ = ‖F₂ i z‖) (z : ℂ) :
    ‖∑' i, F₁ i z‖ = ‖∑' i, F₂ i z‖ := by
  by_cases h : ∃ k : ι, z ∈ B (enc k)
  · rcases h with ⟨k, hk⟩
    have h1 : ∀ i, i ≠ k → F₁ i z = 0 := fun i hik =>
      hsupp₁ i z (Set.disjoint_right.mp (ball_disjoint (henc.ne hik)) hk)
    have h2 : ∀ i, i ≠ k → F₂ i z = 0 := fun i hik =>
      hsupp₂ i z (Set.disjoint_right.mp (ball_disjoint (henc.ne hik)) hk)
    rw [tsum_eq_single k h1, tsum_eq_single k h2, hnorm k z]
  · push Not at h
    have h1 : ∀ i, F₁ i z = 0 := fun i => hsupp₁ i z (h i)
    have h2 : ∀ i, F₂ i z = 0 := fun i => hsupp₂ i z (h i)
    simp [h1, h2]

private lemma tsum_add_disjoint {ι : Type*} {enc : ι → ℕ} (henc : Function.Injective enc)
    (F₁ F₂ : ι → ℂ → ℂ) (hsupp₁ : ∀ i z, z ∉ B (enc i) → F₁ i z = 0)
    (hsupp₂ : ∀ i z, z ∉ B (enc i) → F₂ i z = 0) (z : ℂ) :
    (∑' i, (F₁ i z + F₂ i z)) = (∑' i, F₁ i z) + (∑' i, F₂ i z) := by
  by_cases h : ∃ k : ι, z ∈ B (enc k)
  · rcases h with ⟨k, hk⟩
    have h1 : ∀ i, i ≠ k → F₁ i z = 0 := fun i hik =>
      hsupp₁ i z (Set.disjoint_right.mp (ball_disjoint (henc.ne hik)) hk)
    have h2 : ∀ i, i ≠ k → F₂ i z = 0 := fun i hik =>
      hsupp₂ i z (Set.disjoint_right.mp (ball_disjoint (henc.ne hik)) hk)
    rw [tsum_eq_single k (fun i hik => by simp [h1 i hik, h2 i hik]),
      tsum_eq_single k h1, tsum_eq_single k h2]
  · push Not at h
    simp [fun i => hsupp₁ i z (h i), fun i => hsupp₂ i z (h i)]

/-! ### Step 6: Helper lemmas for `eLpNorm` and Parseval on `L2D` -/

private lemma eLpNorm_two_eq_rpow (g : ℂ → ℂ) :
    eLpNorm g 2 μ = (∫⁻ z, ‖g z‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp

private lemma eLpNorm_two_sq (g : ℂ → ℂ) :
    (eLpNorm g 2 μ) ^ 2 = ∫⁻ z, ‖g z‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_two_eq_rpow, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

private lemma ofReal_norm_sq_eq_eLpNorm_sq (f : L2D) :
    ENNReal.ofReal (‖f‖ ^ 2) = (eLpNorm f 2 μ) ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg f), Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.memLp f).eLpNorm_lt_top.ne]

private lemma parseval_enorm {ι : Type*} (b : HilbertBasis ι ℂ L2D) (f : L2D) :
    (∑' i, ‖inner ℂ (b i) f‖ₑ ^ 2) = (eLpNorm f 2 μ) ^ 2 := by
  have hnorm : ‖b.repr f‖ ^ (2 : ℝ) = ∑' i, ‖(b.repr f : ι → ℂ) i‖ ^ (2 : ℝ) := by
    simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (b.repr f)
  have hnorm' : ‖f‖ ^ 2 = ∑' i, ‖inner ℂ (b i) f‖ ^ 2 := by
    have h1 := hnorm
    rw [b.repr.norm_map] at h1
    simpa [Real.rpow_two, b.repr_apply_apply] using h1
  have hsum : Summable fun i => ‖inner ℂ (b i) f‖ ^ 2 := by
    have hm := lp.memℓp (b.repr f)
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hm
    simpa [Real.rpow_two, b.repr_apply_apply] using hm
  rw [← ofReal_norm_sq_eq_eLpNorm_sq, hnorm',
    ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum]
  refine tsum_congr fun i => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma isFiniteMeasure_μ : IsFiniteMeasure μ := by
  refine ⟨?_⟩
  rw [μ, Measure.restrict_apply_univ]
  exact measure_ball_lt_top

end MO362911Proof

open scoped Topology ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_362911.main := by
  open MeasureTheory TopologicalSpace MO362911Proof OMA.S_mo_362911 in
  have : IsFiniteMeasure μ := isFiniteMeasure_μ
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : SeparableSpace L2D := inferInstance
  -- Pick a Hilbert basis of L²(D) and prove its index type is countable and nonempty
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ L2D
  have : Countable w := by
    refine Pairwise.countable_of_isOpen_disjoint (s := fun i : w => Metric.ball (b i) (1 / 2))
      (fun i j hij => ?_) (fun _ => Metric.isOpen_ball)
      (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rw [Metric.mem_ball, dist_eq_norm] at hxi hxj
    have htri : ‖b i - b j‖ < 1 := by
      have h1 : b i - b j = (b i - x) + (x - b j) := by abel
      rw [h1]
      have h2 := norm_add_le (b i - x) (x - b j)
      rw [norm_sub_rev (b i) x] at h2
      linarith
    have hsq : ‖b i - b j‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]
      norm_num
    nlinarith [norm_nonneg (b i - b j)]
  obtain ⟨enc, henc⟩ := exists_injective_nat w
  -- Constant function 1 on D in L²(D)
  let oneD : L2D := (memLp_const (1 : ℂ)).toLp (fun _ => (1 : ℂ))
  have honeD_pos : 0 < ‖oneD‖ := by
    rw [Lp.norm_def]
    have hcoe : (oneD : ℂ → ℂ) =ᵐ[μ] fun _ => (1 : ℂ) := (memLp_const (1 : ℂ)).coeFn_toLp
    have heq : eLpNorm oneD 2 μ = eLpNorm (fun _ : ℂ => (1 : ℂ)) 2 μ := eLpNorm_congr_ae hcoe
    have hvol_pos : 0 < μ Set.univ := by
      rw [μ, Measure.restrict_apply_univ]
      exact Metric.measure_ball_pos volume (0 : ℂ) zero_lt_one
    have hμ_ne : μ ≠ 0 := fun h0 => by simp [h0] at hvol_pos
    rw [heq, eLpNorm_const (1 : ℂ) (by norm_num) hμ_ne]
    have hvol_ne : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    have hpos : 0 < ‖(1 : ℂ)‖ₑ * (μ Set.univ) ^ (1 / (2 : ℝ≥0∞).toReal) := by
      simp only [enorm_one, one_mul]
      exact ENNReal.rpow_pos hvol_pos hvol_ne
    have hlt : ‖(1 : ℂ)‖ₑ * (μ Set.univ) ^ (1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ := by
      rw [← eLpNorm_const (1 : ℂ) (by norm_num) hμ_ne]
      exact (memLp_const (1 : ℂ)).eLpNorm_lt_top.ne
    exact ENNReal.toReal_pos hpos.ne' hlt
  have hnonempty : Nonempty w := by
    by_contra hempty
    have : IsEmpty w := not_nonempty_iff.mp hempty
    have hzero : b.repr oneD = 0 := by ext i; exact isEmptyElim i
    have hnorm0 : ‖oneD‖ = 0 := by
      rw [← b.repr.norm_map, hzero, norm_zero]
    linarith
  obtain ⟨i₀⟩ := hnonempty
  -- Base operator representative u₀
  let u₀ : L2D → ℂ → ℂ := fun f z => ∑' i : w, inner ℂ (b i) f * ψ (enc i) z
  -- Local finite-sum representation on D: gives C¹ and termwise Wirtinger derivatives
  have hu₀_local : ∀ (f : L2D) {z : ℂ}, z ∈ D →
      ∃ (S : Finset w) (δ : ℝ), 0 < δ ∧
        (∀ y ∈ Metric.ball z δ, u₀ f y = ∑ i ∈ S, inner ℂ (b i) f * ψ (enc i) y) ∧
        (∀ i ∉ S, wirtingerDel (ψ (enc i)) z = 0 ∧ wirtingerDelBar (ψ (enc i)) z = 0) := by
    intro f z hz
    obtain ⟨N, δ, hδ, hloc⟩ := local_finite_balls hz
    let S : Finset w := ((Set.finite_lt_nat N).preimage henc.injOn).toFinset
    refine ⟨S, δ, hδ, fun y hy => ?_, fun i hi => ?_⟩
    · refine tsum_eq_sum fun i hi => ?_
      have hge : N ≤ enc i := by
        by_contra hlt
        exact hi (Set.Finite.mem_toFinset _ |>.mpr (not_le.mp hlt))
      rw [ψ_eq_zero_of_not_mem (enc i) (hloc y hy (enc i) hge), mul_zero]
    · have hge : N ≤ enc i := by
        by_contra hlt
        exact hi (Set.Finite.mem_toFinset _ |>.mpr (not_le.mp hlt))
      have hznot : z ∉ B (enc i) := hloc z (Metric.mem_ball_self hδ) (enc i) hge
      exact ⟨wirtingerDel_ψ_eq_zero_of_not_mem (enc i) hznot,
        wirtingerDelBar_ψ_eq_zero_of_not_mem (enc i) hznot⟩
  have hu₀_contDiff : ∀ f : L2D, ContDiffOn ℝ 1 (u₀ f) D := by
    intro f z hz
    obtain ⟨S, δ, hδ, hEq, -⟩ := hu₀_local f hz
    have hcd : ContDiff ℝ 1 (fun y => ∑ i ∈ S, inner ℂ (b i) f * ψ (enc i) y) :=
      ContDiff.sum fun i _ => contDiff_const.mul (contDiff_ψ (enc i))
    have hev : u₀ f =ᶠ[𝓝 z] fun y => ∑ i ∈ S, inner ℂ (b i) f * ψ (enc i) y :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds z hδ) hEq
    exact (hcd.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  have hu₀_del : ∀ (f : L2D) {z : ℂ}, z ∈ D →
      wirtingerDel (u₀ f) z = ∑' i : w, inner ℂ (b i) f * wirtingerDel (ψ (enc i)) z := by
    intro f z hz
    obtain ⟨S, δ, hδ, hEq, hzero⟩ := hu₀_local f hz
    have hev : u₀ f =ᶠ[𝓝 z] fun y => ∑ i ∈ S, inner ℂ (b i) f * ψ (enc i) y :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds z hδ) hEq
    have hfd : HasFDerivAt (fun y => ∑ i ∈ S, inner ℂ (b i) f * ψ (enc i) y)
        (∑ i ∈ S, inner ℂ (b i) f • fderiv ℝ (ψ (enc i)) z) z :=
      HasFDerivAt.fun_sum fun i _ =>
        ((contDiff_ψ (enc i)).differentiable one_ne_zero z).hasFDerivAt.const_mul (inner ℂ (b i) f)
    have hfd_eq : fderiv ℝ (u₀ f) z = ∑ i ∈ S, inner ℂ (b i) f • fderiv ℝ (ψ (enc i)) z := by
      rw [hev.fderiv_eq, hfd.fderiv]
    have hsum_eq : wirtingerDel (u₀ f) z =
        ∑ i ∈ S, inner ℂ (b i) f * wirtingerDel (ψ (enc i)) z := by
      unfold wirtingerDel
      rw [hfd_eq]
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum_eq, tsum_eq_sum (s := S) fun i hi => by rw [(hzero i hi).1, mul_zero]]
  have hu₀_delBar : ∀ (f : L2D) {z : ℂ}, z ∈ D →
      wirtingerDelBar (u₀ f) z = ∑' i : w, inner ℂ (b i) f * wirtingerDelBar (ψ (enc i)) z := by
    intro f z hz
    obtain ⟨S, δ, hδ, hEq, hzero⟩ := hu₀_local f hz
    have hev : u₀ f =ᶠ[𝓝 z] fun y => ∑ i ∈ S, inner ℂ (b i) f * ψ (enc i) y :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds z hδ) hEq
    have hfd : HasFDerivAt (fun y => ∑ i ∈ S, inner ℂ (b i) f * ψ (enc i) y)
        (∑ i ∈ S, inner ℂ (b i) f • fderiv ℝ (ψ (enc i)) z) z :=
      HasFDerivAt.fun_sum fun i _ =>
        ((contDiff_ψ (enc i)).differentiable one_ne_zero z).hasFDerivAt.const_mul (inner ℂ (b i) f)
    have hfd_eq : fderiv ℝ (u₀ f) z = ∑ i ∈ S, inner ℂ (b i) f • fderiv ℝ (ψ (enc i)) z := by
      rw [hev.fderiv_eq, hfd.fderiv]
    have hsum_eq : wirtingerDelBar (u₀ f) z =
        ∑ i ∈ S, inner ℂ (b i) f * wirtingerDelBar (ψ (enc i)) z := by
      unfold wirtingerDelBar
      rw [hfd_eq]
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum_eq, tsum_eq_sum (s := S) fun i hi => by rw [(hzero i hi).2, mul_zero]]
  -- L² bound and MemLp for u₀ f
  have hu₀_lintegral : ∀ f : L2D,
      ∫⁻ z, ‖u₀ f z‖ₑ ^ 2 ∂μ ≤ Cbound * (eLpNorm f 2 μ) ^ 2 := by
    intro f
    have hpt : (fun z => ‖u₀ f z‖ₑ ^ 2) =
        fun z => ∑' i : w, ‖inner ℂ (b i) f‖ₑ ^ 2 * ‖ψ (enc i) z‖ₑ ^ 2 := by
      ext z
      rw [tsum_enorm_sq_disjoint henc (fun i y => inner ℂ (b i) f * ψ (enc i) y)
        (fun i y hy => by rw [ψ_eq_zero_of_not_mem (enc i) hy, mul_zero])]
      refine tsum_congr fun i => ?_
      rw [enorm_mul, mul_pow]
    have hmeas_ψ : ∀ i : w,
        AEMeasurable (fun z => ‖inner ℂ (b i) f‖ₑ ^ 2 * ‖ψ (enc i) z‖ₑ ^ 2) μ := fun i =>
      (measurable_const.mul
        (continuous_enorm_sq_of_continuous (contDiff_ψ (enc i)).continuous).measurable).aemeasurable
    rw [hpt, lintegral_tsum hmeas_ψ]
    calc (∑' i : w, ∫⁻ z, ‖inner ℂ (b i) f‖ₑ ^ 2 * ‖ψ (enc i) z‖ₑ ^ 2 ∂μ)
        = ∑' i : w, ‖inner ℂ (b i) f‖ₑ ^ 2 * ∫⁻ z, ‖ψ (enc i) z‖ₑ ^ 2 ∂μ := by
          refine tsum_congr fun i => lintegral_const_mul _
            (continuous_enorm_sq_of_continuous (contDiff_ψ (enc i)).continuous).measurable
      _ ≤ ∑' i : w, ‖inner ℂ (b i) f‖ₑ ^ 2 * Cbound :=
          ENNReal.tsum_le_tsum fun i => by gcongr; exact lintegral_ψ_le (enc i)
      _ = Cbound * ∑' i : w, ‖inner ℂ (b i) f‖ₑ ^ 2 := by
          rw [ENNReal.tsum_mul_right, mul_comm]
      _ = Cbound * (eLpNorm f 2 μ) ^ 2 := by rw [parseval_enorm b f]
  have hu₀_memLp : ∀ f : L2D, MemLp (u₀ f) 2 μ := by
    intro f
    refine ⟨(hu₀_contDiff f).continuousOn.aestronglyMeasurable measurableSet_ball, ?_⟩
    rw [eLpNorm_two_eq_rpow]
    have hlt : ∫⁻ z, ‖u₀ f z‖ₑ ^ 2 ∂μ < ⊤ :=
      (hu₀_lintegral f).trans_lt (ENNReal.mul_lt_top Cbound_ne_top.lt_top
        (ENNReal.pow_lt_top (Lp.memLp f).eLpNorm_lt_top))
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne
  -- Build bounded linear operator A₀ : L2D →L[ℂ] L2D
  let A₀_lin : L2D →ₗ[ℂ] L2D :=
    { toFun := fun f => (hu₀_memLp f).toLp (u₀ f)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(hu₀_memLp (f + g)).coeFn_toLp, Lp.coeFn_add ((hu₀_memLp f).toLp (u₀ f))
          ((hu₀_memLp g).toLp (u₀ g)), (hu₀_memLp f).coeFn_toLp, (hu₀_memLp g).coeFn_toLp]
          with z h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]
        have hlin : u₀ (f + g) z = ∑' i : w, (inner ℂ (b i) f * ψ (enc i) z +
            inner ℂ (b i) g * ψ (enc i) z) := by
          refine tsum_congr fun i => ?_
          rw [inner_add_right, add_mul]
        rw [hlin, tsum_add_disjoint henc (fun i y => inner ℂ (b i) f * ψ (enc i) y)
          (fun i y => inner ℂ (b i) g * ψ (enc i) y)
          (fun i y hy => by rw [ψ_eq_zero_of_not_mem (enc i) hy, mul_zero])
          (fun i y hy => by rw [ψ_eq_zero_of_not_mem (enc i) hy, mul_zero])]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(hu₀_memLp (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hu₀_memLp f).toLp (u₀ f)),
          (hu₀_memLp f).coeFn_toLp] with z h1 h2 h3
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, smul_eq_mul, h3]
        have hlin : u₀ (c • f) z = ∑' i : w, c * (inner ℂ (b i) f * ψ (enc i) z) := by
          refine tsum_congr fun i => ?_
          rw [inner_smul_right, mul_assoc]
        rw [hlin, tsum_mul_left] }
  let A₀ : L2D →L[ℂ] L2D :=
    A₀_lin.mkContinuous (Real.sqrt Cbound.toReal) fun f => by
      have hsq_enn : (eLpNorm (A₀_lin f) 2 μ) ^ 2 ≤ Cbound * (eLpNorm f 2 μ) ^ 2 := by
        have hcoe : (A₀_lin f : ℂ → ℂ) =ᵐ[μ] u₀ f := (hu₀_memLp f).coeFn_toLp
        rw [eLpNorm_congr_ae hcoe, eLpNorm_two_sq]
        exact hu₀_lintegral f
      have hsq_real : ‖A₀_lin f‖ ^ 2 ≤ Cbound.toReal * ‖f‖ ^ 2 := by
        rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)),
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal Cbound_ne_top,
          ofReal_norm_sq_eq_eLpNorm_sq, ofReal_norm_sq_eq_eLpNorm_sq]
        exact hsq_enn
      have hrhs : (Real.sqrt Cbound.toReal * ‖f‖) ^ 2 = Cbound.toReal * ‖f‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      rw [← hrhs] at hsq_real
      have hnn : 0 ≤ Real.sqrt Cbound.toReal * ‖f‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f)
      nlinarith [norm_nonneg (A₀_lin f), hnn]
  -- Wirtinger isometry properties for u₀
  have hu₀_del_iso : ∀ f : L2D, eLpNorm (wirtingerDel (u₀ f)) 2 μ = eLpNorm f 2 μ := by
    intro f
    have hsq : ∫⁻ z, ‖wirtingerDel (u₀ f) z‖ₑ ^ 2 ∂μ = (eLpNorm f 2 μ) ^ 2 := by
      have hae : (fun z => ‖wirtingerDel (u₀ f) z‖ₑ ^ 2) =ᵐ[μ]
          fun z => ∑' i : w, ‖inner ℂ (b i) f‖ₑ ^ 2 * ‖wirtingerDel (ψ (enc i)) z‖ₑ ^ 2 := by
        filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
        rw [hu₀_del f hz, tsum_enorm_sq_disjoint henc
          (fun i y => inner ℂ (b i) f * wirtingerDel (ψ (enc i)) y)
          (fun i y hy => by rw [wirtingerDel_ψ_eq_zero_of_not_mem (enc i) hy, mul_zero])]
        refine tsum_congr fun i => ?_
        rw [enorm_mul, mul_pow]
      have hmeas_del : ∀ i : w, Measurable fun z => ‖wirtingerDel (ψ (enc i)) z‖ₑ ^ 2 := by
        intro i
        have hc : Continuous (wirtingerDel (ψ (enc i))) := by
          have hEq : wirtingerDel (ψ (enc i)) = fun z =>
              (cNorm : ℂ) * wirtingerDel (φ (enc i)) z := funext (wirtingerDel_ψ (enc i))
          rw [hEq]
          exact continuous_const.mul (continuous_wirtingerDel_φ (enc i))
        exact (continuous_enorm_sq_of_continuous hc).measurable
      have hmeas_term : ∀ i : w,
          AEMeasurable (fun z => ‖inner ℂ (b i) f‖ₑ ^ 2 * ‖wirtingerDel (ψ (enc i)) z‖ₑ ^ 2) μ :=
        fun i => (measurable_const.mul (hmeas_del i)).aemeasurable
      rw [lintegral_congr_ae hae, lintegral_tsum hmeas_term]
      have hterm : ∀ i : w, ∫⁻ z, ‖inner ℂ (b i) f‖ₑ ^ 2 * ‖wirtingerDel (ψ (enc i)) z‖ₑ ^ 2 ∂μ =
          ‖inner ℂ (b i) f‖ₑ ^ 2 := fun i => by
        rw [lintegral_const_mul _ (hmeas_del i), lintegral_wirtingerDel_ψ (enc i), mul_one]
      simp_rw [hterm]
      exact parseval_enorm b f
    rw [eLpNorm_two_eq_rpow, hsq, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hu₀_delBar_iso : ∀ f : L2D, eLpNorm (wirtingerDelBar (u₀ f)) 2 μ = eLpNorm f 2 μ := by
    intro f
    have hae : ∀ᵐ z ∂μ, ‖wirtingerDelBar (u₀ f) z‖ = ‖wirtingerDel (u₀ f) z‖ := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [hu₀_delBar f hz, hu₀_del f hz]
      exact norm_tsum_congr_disjoint henc
        (fun i y => inner ℂ (b i) f * wirtingerDelBar (ψ (enc i)) y)
        (fun i y => inner ℂ (b i) f * wirtingerDel (ψ (enc i)) y)
        (fun i y hy => by rw [wirtingerDelBar_ψ_eq_zero_of_not_mem (enc i) hy, mul_zero])
        (fun i y hy => by rw [wirtingerDel_ψ_eq_zero_of_not_mem (enc i) hy, mul_zero])
        (fun i y => by rw [norm_mul, norm_mul, norm_wirtingerDelBar_ψ]) z
    rw [eLpNorm_congr_norm_ae hae, hu₀_del_iso f]
  -- Step 7: Add a rank-1 constant shift so A is not a contraction while ∂(Af), ∂̄(Af) are unchanged
  let cBigR : ℝ := (‖A₀ (b i₀)‖ + 2) / ‖oneD‖
  have hcBigR_pos : 0 < cBigR := by positivity
  let cBig : ℂ := (cBigR : ℂ)
  let A : L2D →L[ℂ] L2D := A₀ + (cBig • innerSL ℂ (b i₀)).smulRight oneD
  refine ⟨A, fun f => ?_, b i₀, ?_⟩
  · let u : ℂ → ℂ := fun z => u₀ f z + cBig * inner ℂ (b i₀) f
    refine ⟨u, (hu₀_contDiff f).add contDiffOn_const, ?_, ?_, ?_⟩
    · filter_upwards [(hu₀_memLp f).coeFn_toLp,
        Lp.coeFn_add (A₀ f) ((cBig * inner ℂ (b i₀) f) • oneD),
        Lp.coeFn_smul (cBig * inner ℂ (b i₀) f) oneD,
        (memLp_const (1 : ℂ)).coeFn_toLp] with z h1 h2 h3 h4
      have hA : A f = A₀ f + (cBig * inner ℂ (b i₀) f) • oneD := rfl
      rw [hA, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, h4, mul_one]
      have hA₀ : (A₀ f : ℂ → ℂ) z = ((hu₀_memLp f).toLp (u₀ f) : ℂ → ℂ) z := rfl
      rw [hA₀, h1]
    · have hdel : wirtingerDel u = wirtingerDel (u₀ f) := by
        ext z
        unfold wirtingerDel u
        rw [fderiv_add_const]
      rw [hdel, hu₀_del_iso f]
    · have hdelBar : wirtingerDelBar u = wirtingerDelBar (u₀ f) := by
        ext z
        unfold wirtingerDelBar u
        rw [fderiv_add_const]
      rw [hdelBar, hu₀_delBar_iso f]
  · have hb_norm : ‖b i₀‖ = 1 := b.orthonormal.1 i₀
    have hinner : inner ℂ (b i₀) (b i₀) = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, hb_norm]
      norm_num
    have hA : A (b i₀) = A₀ (b i₀) + cBig • oneD := by
      change A₀ (b i₀) + (cBig * inner ℂ (b i₀) (b i₀)) • oneD = _
      rw [hinner, mul_one]
    have hbig : ‖cBig • oneD‖ = ‖A₀ (b i₀)‖ + 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcBigR_pos]
      dsimp [cBigR]
      field_simp
    have htri : ‖cBig • oneD‖ ≤ ‖A (b i₀)‖ + ‖A₀ (b i₀)‖ := by
      have h1 : cBig • oneD = A (b i₀) - A₀ (b i₀) := by rw [hA]; abel
      rw [h1]
      exact norm_sub_le (A (b i₀)) (A₀ (b i₀))
    linarith
