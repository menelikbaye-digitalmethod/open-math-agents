import OMAStatements.S_mo_245131
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Proof of mo-245131: Mollified approximations from below in H¹(ℝ)

We approximate `u` first by `ψ (· / R) * u` (via dominated convergence),
scale by `λ ∈ (0, 1)`, and mollify with a tight `ContDiffBump.normed`
kernel `φ_δ` so that `v = φ_δ ⋆ (λ ψ_R u)` satisfies `0 ≤ v ≤ u` everywhere
and `‖v - u‖_{H¹} → 0`.
-/

namespace OMA.P245131

open MeasureTheory Metric Set Filter
open scoped Convolution Topology ContDiff

lemma integrable_sq_of_memLp {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    Integrable (fun x => f x ^ 2) volume := by
  have h := hf.integrable_norm_rpow (by norm_num) (by norm_num)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp [ENNReal.toReal_ofNat, Real.norm_eq_abs, sq_abs]

lemma memLp_two_of_integrable_sq {f : ℝ → ℝ} (hm : AEStronglyMeasurable f volume)
    (hi : Integrable (fun x => f x ^ 2) volume) :
    MemLp f 2 volume := by
  refine (integrable_norm_rpow_iff hm (by norm_num) (by norm_num)).mp ?_
  refine hi.congr (Eventually.of_forall fun x => ?_)
  simp [ENNReal.toReal_ofNat, Real.norm_eq_abs, sq_abs]

lemma integrable_sq_of_continuous_hasCompactSupport {f : ℝ → ℝ}
    (hc : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun x => f x ^ 2) volume := by
  have hmul : Integrable (fun x => f x * f x) volume :=
    (hc.mul hc).integrable_of_hasCompactSupport hs.mul_left
  refine hmul.congr (Eventually.of_forall fun x => (sq (f x)).symm)

lemma sq_add_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

lemma sq_add_two_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

lemma l2_contract_convolution {φ h : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hφ_nonneg : ∀ y, 0 ≤ φ y) (hφ_int : ∫ y, φ y = 1)
    (hh : MemLp h 2 volume) :
    MemLp (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) 2 volume ∧
      ∫ x, (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x ^ 2 ≤ ∫ x, h x ^ 2 := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hφ_int_m : Integrable φ volume := hφ_cont.integrable_of_hasCompactSupport hφ_supp
  have hh_sq : Integrable (fun t => h t ^ 2) volume := integrable_sq_of_memLp hh
  have hh_loc : LocallyIntegrable h volume := hh.locallyIntegrable (by norm_num)
  have hconv_cont : Continuous (φ ⋆[L, volume] h) :=
    hφ_supp.continuous_convolution_left L hφ_cont hh_loc
  have hprod : Integrable (fun p : ℝ × ℝ => φ p.2 * h (p.1 - p.2) ^ 2) (volume.prod volume) :=
    hφ_int_m.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hh_sq
  have hI_int : Integrable (fun x => ∫ y, φ y * h (x - y) ^ 2) volume := hprod.integral_prod_left
  have hpt : ∀ x, (φ ⋆[L, volume] h) x ^ 2 ≤ ∫ y, φ y * h (x - y) ^ 2 := by
    intro x
    set c : ℝ := (φ ⋆[L, volume] h) x
    have hc_def : ∫ y, φ y * h (x - y) = c := rfl
    have hint1 : Integrable (fun y => φ y * h (x - y)) volume :=
      (hφ_supp.convolutionExists_left L hφ_cont hh_loc x).integrable
    have hint2 : Integrable (fun y => φ y * h (x - y) ^ 2) volume := by
      rcases hφ_supp.bddAbove_image hφ_cont.norm.continuousOn with ⟨M, hM⟩
      have hbd : ∀ y, ‖φ y‖ ≤ M := by
        intro y
        by_cases hy : y ∈ tsupport φ
        · exact hM ⟨y, hy, rfl⟩
        · have h0y : φ y = 0 := notMem_tsupport_iff_eventuallyEq.mp hy |>.eq_of_nhds
          rw [h0y, norm_zero]
          by_cases hts : (tsupport φ).Nonempty
          · rcases hts with ⟨y₀, hy₀⟩
            exact (norm_nonneg (φ y₀)).trans (hM ⟨y₀, hy₀, rfl⟩)
          · have hφ0 : φ = 0 := by
              ext z
              by_contra hz
              exact hts ⟨z, subset_tsupport _ (Function.mem_support.mpr hz)⟩
            simp [hφ0] at hφ_int
      have hmeas : AEStronglyMeasurable (fun y => φ y * h (x - y) ^ 2) volume :=
        hφ_cont.aestronglyMeasurable.mul (hh_sq.comp_sub_left x).aestronglyMeasurable
      refine (hh_sq.comp_sub_left x |>.const_mul M).mono' hmeas (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nonneg y), abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        ((le_abs_self (φ y)).trans (by simpa [Real.norm_eq_abs] using hbd y)) (sq_nonneg _)
    have hnonneg : 0 ≤ ∫ y, φ y * (h (x - y) - c) ^ 2 :=
      integral_nonneg fun y => mul_nonneg (hφ_nonneg y) (sq_nonneg _)
    have hexp : (fun y => φ y * (h (x - y) - c) ^ 2) =
        (fun y => (φ y * h (x - y) ^ 2 - 2 * c * (φ y * h (x - y))) + c ^ 2 * φ y) := by
      ext y; ring
    rw [hexp] at hnonneg
    have hi1 : Integrable (fun y => φ y * h (x - y) ^ 2 - 2 * c * (φ y * h (x - y))) volume :=
      hint2.sub (hint1.const_mul (2 * c))
    have hi2 : Integrable (fun y => c ^ 2 * φ y) volume := hφ_int_m.const_mul (c ^ 2)
    rw [integral_add hi1 hi2, integral_sub hint2 (hint1.const_mul (2 * c)),
      integral_const_mul, integral_const_mul, hc_def, hφ_int] at hnonneg
    linarith
  have hconv_sq_int : Integrable (fun x => (φ ⋆[L, volume] h) x ^ 2) volume := by
    refine hI_int.mono' (hconv_cont.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt x
  have hmem : MemLp (φ ⋆[L, volume] h) 2 volume :=
    memLp_two_of_integrable_sq hconv_cont.aestronglyMeasurable hconv_sq_int
  refine ⟨hmem, ?_⟩
  calc
    ∫ x, (φ ⋆[L, volume] h) x ^ 2
        ≤ ∫ x, ∫ y, φ y * h (x - y) ^ 2 := integral_mono hconv_sq_int hI_int hpt
    _ = ∫ y, ∫ x, φ y * h (x - y) ^ 2 := integral_integral_swap hprod
    _ = ∫ y, φ y * ∫ x, h (x - y) ^ 2 := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      exact integral_const_mul (φ y) (fun x => h (x - y) ^ 2)
    _ = ∫ y, φ y * ∫ t, h t ^ 2 := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [show (∫ x, h (x - y) ^ 2) = ∫ t, h t ^ 2 from
        integral_sub_right_eq_self (fun t => h t ^ 2) y]
    _ = (∫ y, φ y) * ∫ t, h t ^ 2 := integral_mul_const _ _
    _ = ∫ x, h x ^ 2 := by rw [hφ_int, one_mul]

lemma l2_approx_by_bump_convolution {w : ℝ → ℝ} (hw : MemLp w 2 volume) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > (0 : ℝ), ∀ (φ : ContDiffBump (0 : ℝ)), φ.rOut ≤ δ₀ →
      ∫ x, ((φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x - w x) ^ 2 ≤ η := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hη9 : 0 < η / 9 := by linarith
  have hw2 : MemLp w (ENNReal.ofReal 2) volume := by simpa using hw
  rcases hw2.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num) hη9 with
    ⟨g, hg_supp, hwg_int, hg_cont, hg_mem_real⟩
  have hg_mem : MemLp g 2 volume := by simpa using hg_mem_real
  have hwg_mem : MemLp (w - g) 2 volume := hw.sub hg_mem
  have hwg_sq : ∫ x, (w x - g x) ^ 2 ≤ η / 9 := by
    refine le_trans (le_of_eq ?_) hwg_int
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [Real.norm_eq_abs, sq_abs]
  rcases hg_supp.isBounded.subset_closedBall 0 with ⟨Rg, hRg⟩
  set R₀ : ℝ := max Rg 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right Rg 1)
  have hRg' : tsupport g ⊆ closedBall (0 : ℝ) R₀ := hRg.trans (closedBall_subset_closedBall (le_max_left Rg 1))
  let K : Set ℝ := closedBall (0 : ℝ) (R₀ + 1)
  let K' : Set ℝ := closedBall (0 : ℝ) (R₀ + 2)
  have huc : UniformContinuousOn g K' :=
    (isCompact_closedBall (0 : ℝ) (R₀ + 2)).uniformContinuousOn_of_continuous hg_cont.continuousOn
  set volK : ℝ := 2 * (R₀ + 1)
  have hvolK_pos : 0 < volK := by dsimp [volK]; linarith
  set ε₀ : ℝ := Real.sqrt (η / (9 * volK))
  have hε₀_pos : 0 < ε₀ := Real.sqrt_pos.mpr (by positivity)
  rcases Metric.uniformContinuousOn_iff.mp huc ε₀ hε₀_pos with ⟨δ_uc, hδ_uc, huc_bound⟩
  refine ⟨min (δ_uc / 2) 1, lt_min (by linarith) zero_lt_one, fun φ hφ => ?_⟩
  have hφ_le1 : φ.rOut ≤ 1 := hφ.trans (min_le_right _ _)
  have hφ_le_uc : φ.rOut < δ_uc := by
    have : φ.rOut ≤ δ_uc / 2 := hφ.trans (min_le_left _ _)
    linarith
  have hconv_w_g := l2_contract_convolution φ.continuous_normed φ.hasCompactSupport_normed
    (fun y => φ.nonneg_normed y) φ.integral_normed hwg_mem
  have hdiff_eq : (φ.normed volume ⋆[L, volume] w) - (φ.normed volume ⋆[L, volume] g) =
      φ.normed volume ⋆[L, volume] (w - g) := by
    ext x
    change (∫ y, φ.normed volume y * w (x - y)) - (∫ y, φ.normed volume y * g (x - y)) =
      ∫ y, φ.normed volume y * (w (x - y) - g (x - y))
    have hw_ex : Integrable (fun y => φ.normed volume y * w (x - y)) volume :=
      (φ.hasCompactSupport_normed.convolutionExists_left L φ.continuous_normed
        (hw.locallyIntegrable (by norm_num)) x).integrable
    have hg_ex : Integrable (fun y => φ.normed volume y * g (x - y)) volume :=
      (φ.hasCompactSupport_normed.convolutionExists_left L φ.continuous_normed
        (hg_mem.locallyIntegrable (by norm_num)) x).integrable
    rw [← integral_sub hw_ex hg_ex]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    ring
  have hconv_wg_bound :
      ∫ x, ((φ.normed volume ⋆[L, volume] w) x - (φ.normed volume ⋆[L, volume] g) x) ^ 2 ≤
        η / 9 := by
    have h1 : (fun x => ((φ.normed volume ⋆[L, volume] w) x -
        (φ.normed volume ⋆[L, volume] g) x) ^ 2) =
        fun x => (φ.normed volume ⋆[L, volume] (w - g)) x ^ 2 := by
      ext x
      rw [← Pi.sub_apply, hdiff_eq]
    rw [h1]
    exact hconv_w_g.2.trans hwg_sq
  have hconv_g_supp : ∀ x ∉ K, (φ.normed volume ⋆[L, volume] g) x - g x = 0 := by
    intro x hx
    have hx_dist : R₀ + 1 < |x| := by
      simpa [K, Real.dist_eq, sub_zero, not_le] using hx
    have hxg0 : g x = 0 := by
      by_contra hne
      have hxb := mem_closedBall_zero_iff.mp (hRg' (subset_tsupport _ (Function.mem_support.mpr hne)))
      rw [Real.norm_eq_abs] at hxb
      linarith
    have hconv0 : (φ.normed volume ⋆[L, volume] g) x = 0 := by
      change ∫ y, φ.normed volume y * g (x - y) = 0
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ ball (0 : ℝ) φ.rOut
      · have hy' : |y| < 1 := by
          have : |y| < φ.rOut := by simpa [Real.dist_eq, sub_zero] using hy
          linarith
        have hxy : R₀ < |x - y| := by
          have := abs_sub_abs_le_abs_sub x y
          linarith
        have hgxy : g (x - y) = 0 := by
          by_contra hne
          have hxyb := mem_closedBall_zero_iff.mp (hRg' (subset_tsupport _ (Function.mem_support.mpr hne)))
          rw [Real.norm_eq_abs] at hxyb
          linarith
        simp [hgxy]
      · have hφ0 : φ.normed volume y = 0 := by
          rw [← Function.notMem_support, φ.support_normed_eq]
          exact hy
        simp [hφ0]
    simp [hconv0, hxg0]
  have hconv_g_bound :
      ∀ x ∈ K, ((φ.normed volume ⋆[L, volume] g) x - g x) ^ 2 ≤ η / (9 * volK) := by
    intro x hx
    have hxK' : x ∈ K' := closedBall_subset_closedBall (by linarith) hx
    have hdist : dist ((φ.normed volume ⋆[L, volume] g) x) (g x) ≤ ε₀ := by
      refine φ.dist_normed_convolution_le hg_cont.aestronglyMeasurable fun y hy => ?_
      have hyK' : y ∈ K' := by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
        have hx' : |x| ≤ R₀ + 1 := by
          simpa [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp hx
        have hyx : |y - x| < φ.rOut := by simpa [Real.dist_eq] using hy
        have htri : |y| ≤ |y - x| + |x| := by
          have := abs_add_le (y - x) x
          simpa using this
        linarith
      have hyx : dist y x < δ_uc := (mem_ball.mp hy).trans hφ_le_uc
      exact (huc_bound y hyK' x hxK' hyx).le
    rw [Real.dist_eq] at hdist
    calc
      ((φ.normed volume ⋆[L, volume] g) x - g x) ^ 2
          = |((φ.normed volume ⋆[L, volume] g) x - g x)| ^ 2 := (sq_abs _).symm
      _ ≤ ε₀ ^ 2 := by gcongr
      _ = η / (9 * volK) := Real.sq_sqrt (by positivity)
  have hconv_g_cont : Continuous (fun x => (φ.normed volume ⋆[L, volume] g) x - g x) :=
    (φ.hasCompactSupport_normed.continuous_convolution_left L φ.continuous_normed
      (hg_mem.locallyIntegrable (by norm_num))).sub hg_cont
  have hconv_g_supp_c : HasCompactSupport (fun x => (φ.normed volume ⋆[L, volume] g) x - g x) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (R₀ + 1)) hconv_g_supp
  have hconv_g_sq_int :
      Integrable (fun x => ((φ.normed volume ⋆[L, volume] g) x - g x) ^ 2) volume :=
    integrable_sq_of_continuous_hasCompactSupport hconv_g_cont hconv_g_supp_c
  have hconv_g_l2 :
      ∫ x, ((φ.normed volume ⋆[L, volume] g) x - g x) ^ 2 ≤ η / 9 := by
    have hK_eq : ∫ x, ((φ.normed volume ⋆[L, volume] g) x - g x) ^ 2 =
        ∫ x in K, ((φ.normed volume ⋆[L, volume] g) x - g x) ^ 2 := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      simp [hconv_g_supp x hx]
    rw [hK_eq]
    calc
      ∫ x in K, ((φ.normed volume ⋆[L, volume] g) x - g x) ^ 2
          ≤ ∫ _x in K, η / (9 * volK) := by
        refine setIntegral_mono_on (hconv_g_sq_int.integrableOn)
          (integrableOn_const (hs := measure_closedBall_lt_top.ne)) measurableSet_closedBall
          hconv_g_bound
      _ = (volume.real K) * (η / (9 * volK)) := by rw [setIntegral_const, smul_eq_mul]
      _ = η / 9 := by
        have hvol : volume.real K = volK := by
          dsimp [K, volK]
          rw [Real.closedBall_eq_Icc, zero_sub, zero_add, Real.volume_real_Icc_of_le (by linarith)]
          ring
        rw [hvol]
        field_simp
  have hgw_sq_int : Integrable (fun x => (g x - w x) ^ 2) volume := by
    have h1 : (fun x => (g x - w x) ^ 2) = fun x => (w x - g x) ^ 2 := by ext x; ring
    rw [h1]
    exact integrable_sq_of_memLp hwg_mem
  have hconv_wg_sq_int :
      Integrable (fun x => ((φ.normed volume ⋆[L, volume] w) x -
        (φ.normed volume ⋆[L, volume] g) x) ^ 2) volume := by
    have h1 : (fun x => ((φ.normed volume ⋆[L, volume] w) x -
        (φ.normed volume ⋆[L, volume] g) x) ^ 2) =
        fun x => (φ.normed volume ⋆[L, volume] (w - g)) x ^ 2 := by
      ext x; rw [← Pi.sub_apply, hdiff_eq]
    rw [h1]
    exact integrable_sq_of_memLp hconv_w_g.1
  have htotal_sq_int :
      Integrable (fun x => ((φ.normed volume ⋆[L, volume] w) x - w x) ^ 2) volume := by
    have hmem : MemLp (fun x => (φ.normed volume ⋆[L, volume] w) x - w x) 2 volume := by
      have hcw := l2_contract_convolution φ.continuous_normed φ.hasCompactSupport_normed
        (fun y => φ.nonneg_normed y) φ.integral_normed hw
      exact hcw.1.sub hw
    exact integrable_sq_of_memLp hmem
  have hrhs_int :
      Integrable (fun x => 3 * (((φ.normed volume ⋆[L, volume] w) x -
        (φ.normed volume ⋆[L, volume] g) x) ^ 2 +
        ((φ.normed volume ⋆[L, volume] g) x - g x) ^ 2 + (g x - w x) ^ 2)) volume :=
    ((hconv_wg_sq_int.add hconv_g_sq_int).add hgw_sq_int).const_mul 3
  calc
    ∫ x, ((φ.normed volume ⋆[L, volume] w) x - w x) ^ 2
        ≤ ∫ x, 3 * (((φ.normed volume ⋆[L, volume] w) x -
            (φ.normed volume ⋆[L, volume] g) x) ^ 2 +
            ((φ.normed volume ⋆[L, volume] g) x - g x) ^ 2 + (g x - w x) ^ 2) := by
      refine integral_mono htotal_sq_int hrhs_int fun x => ?_
      have hsplit : (φ.normed volume ⋆[L, volume] w) x - w x =
          ((φ.normed volume ⋆[L, volume] w) x - (φ.normed volume ⋆[L, volume] g) x) +
            ((φ.normed volume ⋆[L, volume] g) x - g x) + (g x - w x) := by ring
      rw [hsplit]
      exact sq_add_three_le _ _ _
    _ = 3 * ((∫ x, ((φ.normed volume ⋆[L, volume] w) x -
            (φ.normed volume ⋆[L, volume] g) x) ^ 2) +
          (∫ x, ((φ.normed volume ⋆[L, volume] g) x - g x) ^ 2) +
          (∫ x, (g x - w x) ^ 2)) := by
      rw [integral_const_mul]
      congr 1
      exact (integral_add (hconv_wg_sq_int.add hconv_g_sq_int) hgw_sq_int).trans
        (congrArg (· + _) (integral_add hconv_wg_sq_int hconv_g_sq_int))
    _ ≤ 3 * (η / 9 + η / 9 + η / 9) := by
      have hgw_eq : ∫ x, (g x - w x) ^ 2 = ∫ x, (w x - g x) ^ 2 := by
        refine integral_congr_ae (Eventually.of_forall fun x => by ring)
      linarith
    _ = η := by ring

lemma deriv_bump_convolution_eq {φ : ContDiffBump (0 : ℝ)} {ψ u du : ℝ → ℝ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (hu_cont : Continuous u) (hu_mem : MemLp u 2 volume) (hdu_mem : MemLp du 2 volume)
    (hibp : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ t, du t * η t = - ∫ t, u t * deriv η t) (lam : ℝ) (x : ℝ) :
    deriv (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun t => lam * (ψ t * u t))) x =
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun t => lam * (deriv ψ t * u t + ψ t * du t))) x := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let g : ℝ → ℝ := fun t => lam * (ψ t * u t)
  have hg_cont : Continuous g := by
    have : Continuous ψ := hψ_cd.continuous
    fun_prop
  have hg_loc : LocallyIntegrable g volume := hg_cont.locallyIntegrable
  have hderiv := ((φ.hasCompactSupport_normed (μ := volume)).hasDerivAt_convolution_left L
    (φ.contDiff_normed (n := 1)) hg_loc x).deriv
  rw [hderiv, convolution_eq_swap, convolution_eq_swap]
  change (∫ t, deriv (φ.normed volume) (x - t) * (lam * (ψ t * u t))) =
    ∫ t, φ.normed volume (x - t) * (lam * (deriv ψ t * u t + ψ t * du t))
  let χ : ℝ → ℝ := fun t => φ.normed volume (x - t) * ψ t
  have hχ_cd : ContDiff ℝ ∞ χ := by
    have h1 : ContDiff ℝ ∞ (fun t => φ.normed volume (x - t)) :=
      φ.contDiff_normed.comp (contDiff_const.sub contDiff_id)
    exact h1.mul hψ_cd
  have hχ_supp : HasCompactSupport χ := hψ_supp.mul_left
  have hχ_deriv : ∀ t, deriv χ t =
      -(deriv (φ.normed volume) (x - t)) * ψ t + φ.normed volume (x - t) * deriv ψ t := by
    intro t
    have hd1 : HasDerivAt (fun s => φ.normed volume (x - s))
        (deriv (φ.normed volume) (x - t) * (-1)) t := by
      have hφ_diff : DifferentiableAt ℝ (φ.normed volume) (x - t) :=
        ((φ.contDiff_normed (n := 1)).differentiable (by simp)).differentiableAt
      have hlin : HasDerivAt (fun s : ℝ => x - s) (0 - 1) t :=
        (hasDerivAt_const t x).sub (hasDerivAt_id t)
      exact (hφ_diff.hasDerivAt.comp t hlin).congr_deriv (by ring)
    have hd2 : HasDerivAt ψ (deriv ψ t) t :=
      (hψ_cd.differentiable (by simp)).differentiableAt.hasDerivAt
    have hd : HasDerivAt χ
        (deriv (φ.normed volume) (x - t) * (-1) * ψ t +
          φ.normed volume (x - t) * deriv ψ t) t := hd1.mul hd2
    rw [hd.deriv]
    ring
  have hibp_χ := hibp χ hχ_cd hχ_supp
  have hdu_loc : LocallyIntegrable du volume := hdu_mem.locallyIntegrable (by norm_num)
  have hu_loc : LocallyIntegrable u volume := hu_mem.locallyIntegrable (by norm_num)
  have hint_du : Integrable (fun t => φ.normed volume (x - t) * (ψ t * du t)) volume := by
    have hcont_c : Continuous (fun t => φ.normed volume (x - t) * ψ t) :=
      (φ.continuous_normed.comp (continuous_const.sub continuous_id)).mul hψ_cd.continuous
    have hsupp_c : HasCompactSupport (fun t => φ.normed volume (x - t) * ψ t) := hψ_supp.mul_left
    have h1 : (fun t => φ.normed volume (x - t) * (ψ t * du t)) =
        fun t => (φ.normed volume (x - t) * ψ t) * du t := by ext t; ring
    rw [h1]
    exact hdu_loc.integrable_smul_left_of_hasCompactSupport hcont_c hsupp_c
  have hint_du' : Integrable (fun t => du t * χ t) volume := by
    refine hint_du.congr (Eventually.of_forall fun t => ?_)
    dsimp [χ]; ring
  have hint_dψ : Integrable (fun t => φ.normed volume (x - t) * (deriv ψ t * u t)) volume := by
    have hcont_c : Continuous (fun t => φ.normed volume (x - t) * deriv ψ t) :=
      (φ.continuous_normed.comp (continuous_const.sub continuous_id)).mul
        (hψ_cd.continuous_deriv (by simp))
    have hsupp_c : HasCompactSupport (fun t => φ.normed volume (x - t) * deriv ψ t) :=
      (hψ_supp.deriv).mul_left
    have h1 : (fun t => φ.normed volume (x - t) * (deriv ψ t * u t)) =
        fun t => (φ.normed volume (x - t) * deriv ψ t) * u t := by ext t; ring
    rw [h1]
    exact hu_loc.integrable_smul_left_of_hasCompactSupport hcont_c hsupp_c
  have hint_u_dχ : Integrable (fun t => u t * deriv χ t) volume :=
    hu_loc.integrable_smul_right_of_hasCompactSupport (hχ_cd.continuous_deriv (by simp))
      hχ_supp.deriv
  have hint_lhs : Integrable (fun t => deriv (φ.normed volume) (x - t) * (ψ t * u t)) volume := by
    have h1 : (fun t => deriv (φ.normed volume) (x - t) * (ψ t * u t)) =
        fun t => φ.normed volume (x - t) * (deriv ψ t * u t) - u t * deriv χ t := by
      ext t
      rw [hχ_deriv t]
      ring
    rw [h1]
    exact hint_dψ.sub hint_u_dχ
  have heq_inner : ∫ t, deriv (φ.normed volume) (x - t) * (ψ t * u t) =
      ∫ t, φ.normed volume (x - t) * (deriv ψ t * u t + ψ t * du t) := by
    have h1 : (fun t => deriv (φ.normed volume) (x - t) * (ψ t * u t)) =
        fun t => φ.normed volume (x - t) * (deriv ψ t * u t) - u t * deriv χ t := by
      ext t; rw [hχ_deriv t]; ring
    have h2 : (fun t => φ.normed volume (x - t) * (deriv ψ t * u t + ψ t * du t)) =
        fun t => φ.normed volume (x - t) * (deriv ψ t * u t) +
          φ.normed volume (x - t) * (ψ t * du t) := by
      ext t; ring
    have h3 : ∫ t, φ.normed volume (x - t) * (ψ t * du t) = ∫ t, du t * χ t := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp [χ]; ring
    rw [h1, integral_sub hint_dψ hint_u_dχ, h2, integral_add hint_dψ hint_du, h3, hibp_χ]
    ring
  have hL : (fun t => deriv (φ.normed volume) (x - t) * (lam * (ψ t * u t))) =
      fun t => lam * (deriv (φ.normed volume) (x - t) * (ψ t * u t)) := by ext t; ring
  have hR : (fun t => φ.normed volume (x - t) * (lam * (deriv ψ t * u t + ψ t * du t))) =
      fun t => lam * (φ.normed volume (x - t) * (deriv ψ t * u t + ψ t * du t)) := by
    ext t; ring
  rw [hL, hR, integral_const_mul, integral_const_mul, heq_inner]

theorem exists_approx_from_below (u du : ℝ → ℝ)
    (hu_cont : Continuous u) (hu_pos : ∀ x, 0 < u x)
    (hu_mem : MemLp u 2 volume) (hdu_mem : MemLp du 2 volume)
    (hibp : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, du x * φ x = - ∫ x, u x * deriv φ x) :
    ∃ u_seq : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ ∞ (u_seq n) ∧ HasCompactSupport (u_seq n)) ∧
      (∀ n x, 0 ≤ u_seq n x ∧ u_seq n x ≤ u x) ∧
      Filter.Tendsto
        (fun n => ∫ x, ((u_seq n x - u x) ^ 2 + (deriv (u_seq n) x - du x) ^ 2))
        Filter.atTop (nhds 0) := by
  let ψ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hψ_cd : ContDiff ℝ ∞ ψ := ψ.contDiff
  have hψ_d_supp : HasCompactSupport (deriv ψ) := ψ.hasCompactSupport.deriv
  have hψ_d_cont : Continuous (deriv ψ) := hψ_cd.continuous_deriv (by simp)
  obtain ⟨M, hM_pos, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv ψ t| ≤ M := by
    rcases hψ_d_supp.bddAbove_image hψ_d_cont.norm.continuousOn with ⟨M, hM⟩
    refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
    by_cases ht : t ∈ tsupport (deriv ψ)
    · exact le_trans (by simpa [Real.norm_eq_abs] using hM ⟨t, ht, rfl⟩) (le_max_left _ _)
    · have h0 : deriv ψ t = 0 := notMem_tsupport_iff_eventuallyEq.mp ht |>.eq_of_nhds
      rw [h0, abs_zero]
      exact le_max_right _ _
  let ψk : ℕ → ℝ → ℝ := fun k x => ψ (x / (k + 1 : ℝ))
  let uk : ℕ → ℝ → ℝ := fun k x => ψk k x * u x
  let duk : ℕ → ℝ → ℝ := fun k x => deriv (ψk k) x * u x + ψk k x * du x
  have hψk_cd : ∀ k, ContDiff ℝ ∞ (ψk k) := fun k =>
    hψ_cd.comp (contDiff_id.div_const _)
  have hψk_supp : ∀ k, HasCompactSupport (ψk k) := fun k => by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (2 * (k + 1 : ℝ))) fun x hx => ?_
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    have hx' : 2 * (k + 1 : ℝ) < |x| := by simpa [Real.dist_eq, sub_zero, not_le] using hx
    refine ψ.zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hk1, le_div_iff₀ hk1]
    exact hx'.le
  have hψk_deriv : ∀ k x, deriv (ψk k) x = deriv ψ (x / (k + 1 : ℝ)) / (k + 1 : ℝ) := by
    intro k x
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun t : ℝ => t / (k + 1 : ℝ)) (1 / (k + 1 : ℝ)) x :=
      (hasDerivAt_id x).div_const (k + 1 : ℝ)
    have hd2 : HasDerivAt ψ (deriv ψ (x / (k + 1 : ℝ))) (x / (k + 1 : ℝ)) :=
      (hψ_cd.differentiable (by simp)).differentiableAt.hasDerivAt
    have hd := (hd2.comp x hd1).deriv
    dsimp [ψk]
    change deriv (ψ ∘ fun t : ℝ => t / (k + 1 : ℝ)) x = deriv ψ (x / (k + 1 : ℝ)) / (k + 1 : ℝ)
    rw [hd]
    ring
  have hu_sq : Integrable (fun x => u x ^ 2) volume := integrable_sq_of_memLp hu_mem
  have hdu_sq : Integrable (fun x => du x ^ 2) volume := integrable_sq_of_memLp hdu_mem
  have htend_trunc :
      Tendsto (fun k : ℕ => ∫ x, ((uk k x - u x) ^ 2 + (duk k x - du x) ^ 2))
        atTop (nhds 0) := by
    let bound : ℝ → ℝ := fun x => u x ^ 2 + 2 * (M ^ 2 * u x ^ 2 + du x ^ 2)
    have hbound_int : Integrable bound volume :=
      hu_sq.add (((hu_sq.const_mul (M ^ 2)).add hdu_sq).const_mul 2)
    rw [show (0 : ℝ) = ∫ _x : ℝ, (0 : ℝ) from by simp]
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro k
      have hm1 : AEStronglyMeasurable (fun x => (uk k x - u x) ^ 2) volume :=
        (((hψk_cd k).continuous.mul hu_cont).sub hu_cont).pow 2 |>.aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun x => (duk k x - du x) ^ 2) volume := by
        have hm_du : AEStronglyMeasurable du volume := hdu_mem.aestronglyMeasurable
        have hm_dψu : AEStronglyMeasurable (fun x => deriv (ψk k) x * u x) volume :=
          ((hψk_cd k).continuous_deriv (by simp)).mul hu_cont |>.aestronglyMeasurable
        have hm_ψdu : AEStronglyMeasurable (fun x => ψk k x * du x) volume :=
          (hψk_cd k).continuous.aestronglyMeasurable.mul hm_du
        exact ((hm_dψu.add hm_ψdu).sub hm_du).pow 2
      exact hm1.add hm2
    · intro k
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hψ0 : 0 ≤ ψk k x := ψ.nonneg
      have hψ1 : ψk k x ≤ 1 := ψ.le_one
      have h1 : (uk k x - u x) ^ 2 ≤ u x ^ 2 := by
        have hfac : (uk k x - u x) ^ 2 = (ψk k x - 1) ^ 2 * u x ^ 2 := by
          dsimp [uk]; ring
        rw [hfac]
        have hsq : (ψk k x - 1) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (u x)]
      have h2 : (duk k x - du x) ^ 2 ≤ 2 * (M ^ 2 * u x ^ 2 + du x ^ 2) := by
        have hfac : duk k x - du x = deriv (ψk k) x * u x + (ψk k x - 1) * du x := by
          dsimp [duk]; ring
        rw [hfac]
        have hd_bd : deriv (ψk k) x ^ 2 ≤ M ^ 2 := by
          rw [hψk_deriv k x]
          have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
          have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith
          have hdiv : |deriv ψ (x / (k + 1 : ℝ)) / (k + 1 : ℝ)| ≤ M := by
            rw [abs_div, abs_of_pos hk_pos]
            exact (div_le_div_of_nonneg_right (hM _) hk_pos.le).trans (div_le_self hM_pos hk1)
          rw [← sq_abs (deriv ψ (x / (k + 1 : ℝ)) / (k + 1 : ℝ))]
          exact pow_le_pow_left₀ (abs_nonneg _) hdiv 2
        have hψ_sq : (ψk k x - 1) ^ 2 ≤ 1 := by nlinarith
        have hsq2 := sq_add_two_le (deriv (ψk k) x * u x) ((ψk k x - 1) * du x)
        calc
          (deriv (ψk k) x * u x + (ψk k x - 1) * du x) ^ 2
              ≤ 2 * ((deriv (ψk k) x * u x) ^ 2 + ((ψk k x - 1) * du x) ^ 2) := hsq2
          _ = 2 * (deriv (ψk k) x ^ 2 * u x ^ 2 + (ψk k x - 1) ^ 2 * du x ^ 2) := by ring
          _ ≤ 2 * (M ^ 2 * u x ^ 2 + du x ^ 2) := by
            gcongr
            exact mul_le_of_le_one_left (sq_nonneg _) hψ_sq
      exact add_le_add h1 h2
    · refine Eventually.of_forall fun x => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt |x|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk => ?_
      have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      have hk_gt : |x| < k + 1 := lt_of_lt_of_le (lt_of_lt_of_le hN (Nat.cast_le.mpr hk)) (by linarith)
      have hdiv_le : |x / (k + 1 : ℝ)| ≤ 1 := by
        rw [abs_div, abs_of_pos hk_pos, div_le_one hk_pos]
        exact hk_gt.le
      have hdiv_lt : |x / (k + 1 : ℝ)| < 1 := by
        rw [abs_div, abs_of_pos hk_pos, div_lt_one hk_pos]
        exact hk_gt
      have hψk_one : ψk k x = 1 := ψ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hdiv_le)
      have hd_zero : deriv (ψk k) x = 0 := by
        rw [hψk_deriv k x]
        have hev : ψ =ᶠ[𝓝 (x / (k + 1 : ℝ))] 1 :=
          ψ.eventuallyEq_one_of_mem_ball (mem_ball_zero_iff.mpr hdiv_lt)
        rw [hev.deriv_eq]
        simp
      simp [uk, duk, hψk_one, hd_zero]
  have step_n : ∀ n : ℕ, ∃ v : ℝ → ℝ,
      (ContDiff ℝ ∞ v ∧ HasCompactSupport v) ∧
      (∀ x, 0 ≤ v x ∧ v x ≤ u x) ∧
      ∫ x, ((v x - u x) ^ 2 + (deriv v x - du x) ^ 2) ≤ 1 / (n + 1 : ℝ) := by
    intro n
    set ε : ℝ := 1 / (n + 1 : ℝ)
    have hε : 0 < ε := by positivity
    have hε9 : 0 < ε / 18 := by linarith
    rcases (Metric.tendsto_atTop.mp htend_trunc) (ε / 18) hε9 with ⟨K, hK⟩
    have htrunc_le : ∫ x, ((uk K x - u x) ^ 2 + (duk K x - du x) ^ 2) ≤ ε / 18 := by
      have := hK K le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x => by positivity)] at this
      exact this.le
    set R : ℝ := (K + 1 : ℝ)
    have hR_pos : 0 < R := by positivity
    let ψR := ψk K
    let uR := uk K
    let duR := duk K
    have hψR_cd : ContDiff ℝ ∞ ψR := hψk_cd K
    have hψR_supp : HasCompactSupport ψR := hψk_supp K
    have huR_cont : Continuous uR := hψR_cd.continuous.mul hu_cont
    have huR_supp : HasCompactSupport uR := hψR_supp.mul_right
    have huR_mem : MemLp uR 2 volume := by
      refine memLp_two_of_integrable_sq huR_cont.aestronglyMeasurable ?_
      refine hu_sq.mono' (huR_cont.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hψ0 : 0 ≤ ψR x := ψ.nonneg
      have hψ1 : ψR x ≤ 1 := ψ.le_one
      have hψ_sq : ψR x ^ 2 ≤ 1 := by nlinarith
      have : uR x ^ 2 = ψR x ^ 2 * u x ^ 2 := by dsimp [uR, uk]; ring
      rw [this]
      exact mul_le_of_le_one_left (sq_nonneg _) hψ_sq
    have hduR_mem : MemLp duR 2 volume := by
      have hm_dψu : AEStronglyMeasurable (fun x => deriv ψR x * u x) volume :=
        (hψR_cd.continuous_deriv (by simp)).mul hu_cont |>.aestronglyMeasurable
      have hm_ψdu : AEStronglyMeasurable (fun x => ψR x * du x) volume :=
        hψR_cd.continuous.aestronglyMeasurable.mul hdu_mem.aestronglyMeasurable
      refine memLp_two_of_integrable_sq (hm_dψu.add hm_ψdu) ?_
      refine ((hu_sq.const_mul (M ^ 2)).add hdu_sq).const_mul 2 |>.mono'
        ((hm_dψu.add hm_ψdu).pow 2) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hψ0 : 0 ≤ ψR x := ψ.nonneg
      have hψ1 : ψR x ≤ 1 := ψ.le_one
      have hd_bd : deriv ψR x ^ 2 ≤ M ^ 2 := by
        dsimp [ψR]
        rw [hψk_deriv K x]
        have hk_pos : (0 : ℝ) < (K + 1 : ℝ) := by positivity
        have hk1 : (1 : ℝ) ≤ (K + 1 : ℝ) := by linarith
        have hdiv : |deriv ψ (x / (K + 1 : ℝ)) / (K + 1 : ℝ)| ≤ M := by
          rw [abs_div, abs_of_pos hk_pos]
          exact (div_le_div_of_nonneg_right (hM _) hk_pos.le).trans (div_le_self hM_pos hk1)
        rw [← sq_abs (deriv ψ (x / (K + 1 : ℝ)) / (K + 1 : ℝ))]
        exact pow_le_pow_left₀ (abs_nonneg _) hdiv 2
      have hsq2 := sq_add_two_le (deriv ψR x * u x) (ψR x * du x)
      have hψ_sq : ψR x ^ 2 ≤ 1 := by nlinarith
      calc
        duR x ^ 2 ≤ 2 * ((deriv ψR x * u x) ^ 2 + (ψR x * du x) ^ 2) := hsq2
        _ = 2 * (deriv ψR x ^ 2 * u x ^ 2 + ψR x ^ 2 * du x ^ 2) := by ring
        _ ≤ 2 * (M ^ 2 * u x ^ 2 + du x ^ 2) := by
          gcongr
          exact mul_le_of_le_one_left (sq_nonneg _) hψ_sq
    set S_norm : ℝ := ∫ x, (uR x ^ 2 + duR x ^ 2)
    have huR_sq : Integrable (fun x => uR x ^ 2) volume := integrable_sq_of_memLp huR_mem
    have hduR_sq : Integrable (fun x => duR x ^ 2) volume := integrable_sq_of_memLp hduR_mem
    have hS_nonneg : 0 ≤ S_norm := integral_nonneg fun x => by positivity
    set lam : ℝ := 1 - min (1 / 2) (Real.sqrt (ε / (18 * max 1 S_norm)))
    have hlam_pos : 0 < lam := by
      have : min (1 / 2 : ℝ) (Real.sqrt (ε / (18 * max 1 S_norm))) ≤ 1 / 2 := min_le_left _ _
      linarith
    have hlam_lt1 : lam < 1 := by
      have hsq_pos : 0 < Real.sqrt (ε / (18 * max 1 S_norm)) := Real.sqrt_pos.mpr (by positivity)
      have : 0 < min (1 / 2 : ℝ) (Real.sqrt (ε / (18 * max 1 S_norm))) := lt_min (by norm_num) hsq_pos
      linarith
    have hlam_sq : (1 - lam) ^ 2 * S_norm ≤ ε / 18 := by
      have h1 : 1 - lam ≤ Real.sqrt (ε / (18 * max 1 S_norm)) := by
        dsimp [lam]; linarith [min_le_right (1 / 2 : ℝ) (Real.sqrt (ε / (18 * max 1 S_norm)))]
      have h2 : (1 - lam) ^ 2 ≤ ε / (18 * max 1 S_norm) := by
        calc
          (1 - lam) ^ 2 ≤ (Real.sqrt (ε / (18 * max 1 S_norm))) ^ 2 := by gcongr
          _ = ε / (18 * max 1 S_norm) := Real.sq_sqrt (by positivity)
      calc
        (1 - lam) ^ 2 * S_norm ≤ (ε / (18 * max 1 S_norm)) * S_norm := by
          gcongr
        _ ≤ (ε / (18 * max 1 S_norm)) * max 1 S_norm := by
          gcongr; exact le_max_right 1 S_norm
        _ = ε / 18 := by
          have hm : max 1 S_norm ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left 1 S_norm)).ne'
          field_simp
    have hcompact_nonempty : (closedBall (0 : ℝ) (2 * R + 1)).Nonempty :=
      ⟨0, mem_closedBall_self (by positivity)⟩
    rcases (isCompact_closedBall (0 : ℝ) (2 * R + 1)).exists_isMinOn
        hcompact_nonempty hu_cont.continuousOn with ⟨xm, hxm_mem, hxm_min⟩
    set m : ℝ := u xm
    have hm_pos : 0 < m := hu_pos xm
    have hm_le : ∀ x ∈ closedBall (0 : ℝ) (2 * R + 1), m ≤ u x := fun x hx => hxm_min hx
    have huc_uR : UniformContinuous (lam • uR) :=
      (huR_supp.smul_left).uniformContinuous_of_continuous (huR_cont.const_smul lam)
    rcases Metric.uniformContinuous_iff.mp huc_uR ((1 - lam) * m) (by positivity) with
      ⟨δu, hδu, hδu_bound⟩
    rcases l2_approx_by_bump_convolution (huR_mem.const_mul lam) hε9 with ⟨δ1, hδ1, hδ1_bound⟩
    rcases l2_approx_by_bump_convolution (hduR_mem.const_mul lam) hε9 with ⟨δ2, hδ2, hδ2_bound⟩
    set δ : ℝ := min 1 (min (δu / 2) (min δ1 δ2))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (by linarith) (lt_min hδ1 hδ2))
    let φ : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by linarith, by linarith⟩
    let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
    let v : ℝ → ℝ := φ.normed volume ⋆[L, volume] (fun t => lam * uR t)
    have hv_cd : ContDiff ℝ ∞ v :=
      (φ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left L φ.contDiff_normed
        ((huR_cont.const_mul lam).locallyIntegrable)
    have hv_supp : HasCompactSupport v :=
      (φ.hasCompactSupport_normed (μ := volume)).convolution L (huR_supp.comp_left (mul_zero lam))
    have hv_nonneg : ∀ x, 0 ≤ v x := by
      intro x
      refine integral_nonneg fun y => ?_
      refine mul_nonneg (φ.nonneg_normed y) (mul_nonneg hlam_pos.le ?_)
      exact mul_nonneg ψ.nonneg (hu_pos _).le
    have hv_le : ∀ x, v x ≤ u x := by
      intro x
      by_cases hx : x ∈ closedBall (0 : ℝ) (2 * R + 1)
      · have hdist : dist (v x) (lam * uR x) ≤ (1 - lam) * m := by
          refine φ.dist_normed_convolution_le (huR_cont.const_mul lam).aestronglyMeasurable
            fun y hy => ?_
          have hy' : dist y x < δu := by
            have hy1 : dist y x < δ := hy
            have hy2 : δ ≤ δu / 2 := (min_le_right _ _).trans (min_le_left _ _)
            linarith
          exact (hδu_bound hy').le
        have hv_ub : v x ≤ lam * uR x + (1 - lam) * m := by
          have := (abs_le.mp (by simpa [Real.dist_eq] using hdist)).2
          linarith
        have huR_le : uR x ≤ u x := by
          dsimp [uR, uk]
          exact mul_le_of_le_one_left (hu_pos x).le ψ.le_one
        have hm_x : m ≤ u x := hm_le x hx
        nlinarith [hlam_pos, hlam_lt1]
      · have hx_dist : 2 * R + 1 < |x| := by
          simpa [Real.dist_eq, sub_zero, not_le] using hx
        have hv0 : v x = 0 := by
          change ∫ y, φ.normed volume y * (lam * uR (x - y)) = 0
          refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
          by_cases hy : y ∈ ball (0 : ℝ) φ.rOut
          · have hy1 : |y| < 1 := by
              have : |y| < δ := by simpa [φ, Real.dist_eq, sub_zero] using hy
              have hδ1' : δ ≤ 1 := min_le_left _ _
              linarith
            have hxy : 2 * R < |x - y| := by
              have := abs_sub_abs_le_abs_sub x y
              linarith
            have hψ0 : ψR (x - y) = 0 := by
              refine ψ.zero_of_le_dist ?_
              rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hR_pos, le_div_iff₀ hR_pos]
              dsimp [ψ]
              linarith
            simp [uR, uk, ψR, ψk, hψ0]
          · have hφ0 : φ.normed volume y = 0 := by
              rw [← Function.notMem_support, φ.support_normed_eq]
              exact hy
            simp [hφ0]
        rw [hv0]
        exact (hu_pos x).le
    have hderiv_v : ∀ x, deriv v x =
        (φ.normed volume ⋆[L, volume] (fun t => lam * duR t)) x := by
      intro x
      exact deriv_bump_convolution_eq hψR_cd hψR_supp hu_cont hu_mem hdu_mem hibp lam x
    have hv_l2_close : ∫ x, (v x - lam * uR x) ^ 2 ≤ ε / 18 :=
      hδ1_bound φ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hdv_l2_close :
        ∫ x, ((φ.normed volume ⋆[L, volume] (fun t => lam * duR t)) x - lam * duR x) ^ 2 ≤
          ε / 18 :=
      hδ2_bound φ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hv_mem : MemLp v 2 volume :=
      memLp_two_of_integrable_sq hv_cd.continuous.aestronglyMeasurable
        (integrable_sq_of_continuous_hasCompactSupport hv_cd.continuous hv_supp)
    have hdv_mem : MemLp (deriv v) 2 volume := by
      have hdc : Continuous (deriv v) := hv_cd.continuous_deriv (by simp)
      have hds : HasCompactSupport (deriv v) := hv_supp.deriv
      exact memLp_two_of_integrable_sq hdc.aestronglyMeasurable
        (integrable_sq_of_continuous_hasCompactSupport hdc hds)
    have h_diff_u : Integrable (fun x => (v x - u x) ^ 2) volume :=
      integrable_sq_of_memLp (hv_mem.sub hu_mem)
    have h_diff_du : Integrable (fun x => (deriv v x - du x) ^ 2) volume :=
      integrable_sq_of_memLp (hdv_mem.sub hdu_mem)
    have h1_int : Integrable (fun x => (v x - lam * uR x) ^ 2) volume :=
      integrable_sq_of_memLp (hv_mem.sub (huR_mem.const_mul lam))
    have h2_int : Integrable (fun x => ((lam - 1) * uR x) ^ 2) volume :=
      integrable_sq_of_memLp (huR_mem.const_mul (lam - 1))
    have h3_int : Integrable (fun x => (uR x - u x) ^ 2) volume :=
      integrable_sq_of_memLp (huR_mem.sub hu_mem)
    have hd1_int : Integrable (fun x => (deriv v x - lam * duR x) ^ 2) volume := by
      have heq : (fun x => (deriv v x - lam * duR x) ^ 2) =
          fun x => ((φ.normed volume ⋆[L, volume] (fun t => lam * duR t)) x - lam * duR x) ^ 2 := by
        ext x; rw [hderiv_v x]
      rw [heq]
      have hcw := l2_contract_convolution φ.continuous_normed φ.hasCompactSupport_normed
        (fun y => φ.nonneg_normed y) φ.integral_normed (hduR_mem.const_mul lam)
      exact integrable_sq_of_memLp (hcw.1.sub (hduR_mem.const_mul lam))
    have hd2_int : Integrable (fun x => ((lam - 1) * duR x) ^ 2) volume :=
      integrable_sq_of_memLp (hduR_mem.const_mul (lam - 1))
    have hd3_int : Integrable (fun x => (duR x - du x) ^ 2) volume :=
      integrable_sq_of_memLp (hduR_mem.sub hdu_mem)
    have hu_split_int : ∫ x, (v x - u x) ^ 2 ≤
        3 * ((∫ x, (v x - lam * uR x) ^ 2) + (∫ x, ((lam - 1) * uR x) ^ 2) +
          (∫ x, (uR x - u x) ^ 2)) := by
      have hrhs : Integrable (fun x => 3 * ((v x - lam * uR x) ^ 2 + ((lam - 1) * uR x) ^ 2 +
          (uR x - u x) ^ 2)) volume := ((h1_int.add h2_int).add h3_int).const_mul 3
      calc
        ∫ x, (v x - u x) ^ 2
            ≤ ∫ x, 3 * ((v x - lam * uR x) ^ 2 + ((lam - 1) * uR x) ^ 2 +
                (uR x - u x) ^ 2) := by
          refine integral_mono h_diff_u hrhs fun x => ?_
          rw [show v x - u x = (v x - lam * uR x) + ((lam - 1) * uR x) + (uR x - u x) by ring]
          exact sq_add_three_le _ _ _
        _ = 3 * ((∫ x, (v x - lam * uR x) ^ 2) + (∫ x, ((lam - 1) * uR x) ^ 2) +
              (∫ x, (uR x - u x) ^ 2)) := by
          rw [integral_const_mul]
          congr 1
          exact (integral_add (h1_int.add h2_int) h3_int).trans
            (congrArg (· + _) (integral_add h1_int h2_int))
    have hdu_split_int : ∫ x, (deriv v x - du x) ^ 2 ≤
        3 * ((∫ x, (deriv v x - lam * duR x) ^ 2) + (∫ x, ((lam - 1) * duR x) ^ 2) +
          (∫ x, (duR x - du x) ^ 2)) := by
      have hrhs : Integrable (fun x => 3 * ((deriv v x - lam * duR x) ^ 2 +
          ((lam - 1) * duR x) ^ 2 + (duR x - du x) ^ 2)) volume :=
        ((hd1_int.add hd2_int).add hd3_int).const_mul 3
      calc
        ∫ x, (deriv v x - du x) ^ 2
            ≤ ∫ x, 3 * ((deriv v x - lam * duR x) ^ 2 + ((lam - 1) * duR x) ^ 2 +
                (duR x - du x) ^ 2) := by
          refine integral_mono h_diff_du hrhs fun x => ?_
          rw [show deriv v x - du x =
            (deriv v x - lam * duR x) + ((lam - 1) * duR x) + (duR x - du x) by ring]
          exact sq_add_three_le _ _ _
        _ = 3 * ((∫ x, (deriv v x - lam * duR x) ^ 2) + (∫ x, ((lam - 1) * duR x) ^ 2) +
              (∫ x, (duR x - du x) ^ 2)) := by
          rw [integral_const_mul]
          congr 1
          exact (integral_add (hd1_int.add hd2_int) hd3_int).trans
            (congrArg (· + _) (integral_add hd1_int hd2_int))
    have hscale_sum :
        (∫ x, ((lam - 1) * uR x) ^ 2) + (∫ x, ((lam - 1) * duR x) ^ 2) = (1 - lam) ^ 2 * S_norm := by
      have ha : (fun x => ((lam - 1) * uR x) ^ 2) = fun x => (1 - lam) ^ 2 * uR x ^ 2 := by
        ext x; ring
      have hb : (fun x => ((lam - 1) * duR x) ^ 2) = fun x => (1 - lam) ^ 2 * duR x ^ 2 := by
        ext x; ring
      rw [ha, hb, integral_const_mul, integral_const_mul, ← mul_add,
        ← integral_add huR_sq hduR_sq]
    have htrunc_sum :
        (∫ x, (uR x - u x) ^ 2) + (∫ x, (duR x - du x) ^ 2) ≤ ε / 18 := by
      rwa [← integral_add h3_int hd3_int]
    have hdv_eq : ∫ x, (deriv v x - lam * duR x) ^ 2 ≤ ε / 18 := by
      refine le_trans (le_of_eq ?_) hdv_l2_close
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hderiv_v x]
    refine ⟨v, ⟨hv_cd, hv_supp⟩, fun x => ⟨hv_nonneg x, hv_le x⟩, ?_⟩
    rw [integral_add h_diff_u h_diff_du]
    linarith
  choose u_seq hu_smooth hu_bounds hu_err using step_n
  refine ⟨u_seq, hu_smooth, hu_bounds, ?_⟩
  refine squeeze_zero (fun n => integral_nonneg fun x => by positivity) hu_err ?_
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

end OMA.P245131

theorem OMA.solution : type_of% @OMA.S_mo_245131.main :=
  OMA.P245131.exists_approx_from_below
