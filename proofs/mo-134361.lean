import OMAStatements.S_mo_134361
import Mathlib

namespace P134361

open Filter Topology Set

lemma realGamma_der (x : ℝ) (hx : 0 < x) :
    DifferentiableAt ℝ (Real.log ∘ Real.Gamma) x := by
  refine ((Real.differentiableAt_Gamma ?_).log (Real.Gamma_ne_zero ?_)) <;>
    exact fun m ↦ ne_of_gt (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])

lemma der_rec (x : ℝ) (hx : 0 < x) :
    deriv (Real.log ∘ Real.Gamma) (x + 1) = deriv (Real.log ∘ Real.Gamma) x + 1 / x := by
  have h_rec (x : ℝ) (hx : 0 < x) : (Real.log ∘ Real.Gamma) (x + 1) =
      (Real.log ∘ Real.Gamma) x + Real.log x := by
    simp only [Function.comp_apply, Real.Gamma_add_one hx.ne',
      Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne', add_comm]
  rw [← deriv_comp_add_const, one_div, ← Real.deriv_log,
    ← deriv_add (realGamma_der x hx) (Real.differentiableAt_log hx.ne')]
  apply EventuallyEq.deriv_eq
  filter_upwards [eventually_gt_nhds hx] using h_rec

lemma der_nat (x : ℝ) (hx : 0 < x) (m : ℕ) :
    deriv (Real.log ∘ Real.Gamma) (x + m) = deriv (Real.log ∘ Real.Gamma) x +
      ∑ j ∈ Finset.range m, 1 / (x + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc, der_rec _ (by positivity), ih]
    ring

lemma der_mono : MonotoneOn (deriv (Real.log ∘ Real.Gamma)) (Ioi 0) :=
  Real.convexOn_log_Gamma.monotoneOn_deriv fun x hx => realGamma_der x hx

lemma der_diff_tendsto (x : ℝ) (hx : 0 < x) :
    Tendsto (fun N : ℕ => deriv (Real.log ∘ Real.Gamma) (1 + N) -
      deriv (Real.log ∘ Real.Gamma) (x + N)) atTop (𝓝 0) := by
  set d := deriv (Real.log ∘ Real.Gamma)
  set m := ⌈x⌉₊ + 1
  have hm1 : (1 : ℝ) ≤ m := by simp [m]
  have hxm : x ≤ m := by
    have := Nat.le_ceil x; simp only [m, Nat.cast_add, Nat.cast_one]; linarith
  have key : ∀ N : ℕ, 1 ≤ N → |d (1 + N) - d (x + N)| ≤ m / N := by
    intro N hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hup : d ((N : ℝ) + m) - d N ≤ m / N := by
      rw [show d ((N : ℝ) + m) = _ from der_nat (N : ℝ) (by positivity) m]
      have : ∑ j ∈ Finset.range m, 1 / ((N : ℝ) + j) ≤ ∑ j ∈ Finset.range m, 1 / (N : ℝ) :=
        Finset.sum_le_sum fun j _ => one_div_le_one_div_of_le (by positivity) (by simp)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
      have e : (m : ℝ) * (1 / N) = m / N := by ring
      linarith
    have mem : ∀ y : ℝ, 0 < y → y ∈ Ioi (0 : ℝ) := fun y hy => hy
    have a1 : d N ≤ d (1 + N) := der_mono (mem _ (by positivity)) (mem _ (by positivity))
      (by linarith)
    have a2 : d (1 + N) ≤ d (N + m) := der_mono (mem _ (by positivity)) (mem _ (by positivity))
      (by linarith)
    have a3 : d N ≤ d (x + N) := der_mono (mem _ (by positivity)) (mem _ (by positivity))
      (by linarith)
    have a4 : d (x + N) ≤ d (N + m) := der_mono (mem _ (by positivity)) (mem _ (by positivity))
      (by linarith)
    rw [abs_le]; constructor <;> linarith
  have ht : Tendsto (fun N : ℕ => (m : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (m : ℝ)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun N => abs_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop 1] with N hN using key N hN

lemma partial_eq (x : ℝ) (hx : 0 < x) (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + x)) =
      deriv (Real.log ∘ Real.Gamma) x - deriv (Real.log ∘ Real.Gamma) 1 +
        (deriv (Real.log ∘ Real.Gamma) (1 + N) - deriv (Real.log ∘ Real.Gamma) (x + N)) := by
  rw [der_nat x hx N, der_nat 1 one_pos N, Finset.sum_sub_distrib]
  have : ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) = ∑ n ∈ Finset.range N, 1 / (1 + (n : ℝ)) :=
    Finset.sum_congr rfl fun n _ => by rw [add_comm]
  have h2 : ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + x) = ∑ n ∈ Finset.range N, 1 / (x + (n : ℝ)) :=
    Finset.sum_congr rfl fun n _ => by rw [add_comm]
  rw [this, h2]; ring


lemma slit_bound (z : ℂ) (hz : z ∈ Complex.slitPlane) :
    ∃ c > 0, ∀ n : ℕ, c * ((n : ℝ) + 1) ≤ ‖(n : ℂ) + z‖ := by
  rcases Complex.mem_slitPlane_iff.1 hz with h | h
  · refine ⟨min 1 z.re, lt_min one_pos h, fun n => ?_⟩
    have h1 := Complex.abs_re_le_norm ((n : ℂ) + z)
    simp only [Complex.add_re, Complex.natCast_re] at h1
    have h2 : (n : ℝ) + z.re ≤ |(n : ℝ) + z.re| := le_abs_self _
    have h3 : min 1 z.re * (n : ℝ) ≤ n := by
      have := min_le_left 1 z.re
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h4 := min_le_right 1 z.re
    nlinarith
  · set b := |z.im|
    set M := ‖z‖
    have hb : 0 < b := abs_pos.2 h
    have hM : 0 ≤ M := norm_nonneg _
    refine ⟨min b 1 / (M + 2), by positivity, fun n => ?_⟩
    have h1 : b ≤ ‖(n : ℂ) + z‖ := by
      have := Complex.abs_im_le_norm ((n : ℂ) + z)
      simpa [b] using this
    have h2 : (n : ℝ) - M ≤ ‖(n : ℂ) + z‖ := by
      have := norm_add_le ((n : ℂ) + z) (-z)
      simp only [add_neg_cancel_right, Complex.norm_natCast, norm_neg] at this
      linarith
    have hmb : min b 1 ≤ b := min_le_left _ _
    have hm1 : min b 1 ≤ 1 := min_le_right _ _
    have hm0 : 0 < min b 1 := lt_min hb one_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    by_cases hn : (n : ℝ) + 1 ≤ M + 2
    · nlinarith
    · push Not at hn
      nlinarith

lemma summable_sq : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  simpa using this

lemma term_bound (z : ℂ) (c : ℝ) (hc : 0 < c) (n : ℕ) (h : c * ((n : ℝ) + 1) ≤ ‖(n : ℂ) + z‖) :
    ‖1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z)‖ ≤ (‖z‖ + 1) / c * (1 / ((n : ℝ) + 1) ^ 2) := by
  have hn1 : (n : ℂ) + 1 ≠ 0 := by
    have : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast Nat.succ_ne_zero n
  have hpos : 0 < c * ((n : ℝ) + 1) := by positivity
  have hnz : (n : ℂ) + z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; linarith
  have e : 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z) = (z - 1) / (((n : ℂ) + 1) * ((n : ℂ) + z)) := by
    field_simp; ring
  rw [e, norm_div, norm_mul]
  have hn1' : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hn1']
  have hz1 : ‖z - 1‖ ≤ ‖z‖ + 1 := by
    have := norm_sub_le z 1; simpa using this
  rw [div_le_iff₀ (by positivity)]
  have hk : (‖z‖ + 1) / c * (1 / ((n : ℝ) + 1) ^ 2) * (((n : ℝ) + 1) * ‖(n : ℂ) + z‖)
      = (‖z‖ + 1) * (‖(n : ℂ) + z‖ / (c * ((n : ℝ) + 1))) := by
    field_simp
  rw [hk]
  have : 1 ≤ ‖(n : ℂ) + z‖ / (c * ((n : ℝ) + 1)) := by
    rw [le_div_iff₀ hpos]; linarith
  nlinarith [norm_nonneg z]

noncomputable def S (z : ℂ) : ℂ := ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))

lemma summ_S (z : ℂ) (hz : z ∈ Complex.slitPlane) :
    Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z)) := by
  obtain ⟨c, hc, h⟩ := slit_bound z hz
  exact Summable.of_norm_bounded (summable_sq.mul_left ((‖z‖ + 1) / c))
    (fun n => term_bound z c hc n (h n))

lemma diff_S : DifferentiableOn ℂ S Complex.slitPlane := by
  intro z0 hz0
  obtain ⟨c, hc, h⟩ := slit_bound z0 hz0
  have hr : 0 < c / 2 := by positivity
  have hball : ∀ w ∈ Metric.ball z0 (c / 2), ∀ n : ℕ,
      c / 2 * ((n : ℝ) + 1) ≤ ‖(n : ℂ) + w‖ ∧ ‖w‖ ≤ ‖z0‖ + c / 2 := by
    intro w hw n
    rw [Metric.mem_ball, dist_eq_norm] at hw
    constructor
    · have h1 := norm_sub_norm_le ((n : ℂ) + z0) (z0 - w)
      have e : (n : ℂ) + z0 - (z0 - w) = (n : ℂ) + w := by ring
      rw [e] at h1
      have h2 : ‖z0 - w‖ < c / 2 := by rw [norm_sub_rev]; exact hw
      have := h n
      have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    · have := norm_le_insert' w z0
      linarith
  have hd : DifferentiableOn ℂ S (Metric.ball z0 (c / 2)) := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (summable_sq.mul_left ((‖z0‖ + c / 2 + 1) / (c / 2))) _ Metric.isOpen_ball
    · intro n w hw
      obtain ⟨h1, h2⟩ := hball w hw n
      refine (term_bound w (c / 2) hr n h1).trans ?_
      gcongr
    · intro n
      apply DifferentiableOn.sub (differentiableOn_const _)
      apply DifferentiableOn.div (differentiableOn_const _)
        ((differentiableOn_const _).add differentiableOn_id)
      intro w hw h0
      have := (hball w hw n).1
      rw [h0, norm_zero] at this
      have : 0 < c / 2 * ((n : ℝ) + 1) := by positivity
      linarith
  exact (hd.differentiableAt (Metric.ball_mem_nhds z0 hr)).differentiableWithinAt

lemma not_negnat (z : ℂ) (hz : z ∈ Complex.slitPlane) : ∀ m : ℕ, z ≠ -m := by
  intro m h
  rw [h] at hz
  rcases Complex.mem_slitPlane_iff.1 hz with h1 | h1
  · simp at h1; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  · simp at h1

lemma diff_psi : DifferentiableOn ℂ Complex.digamma Complex.slitPlane := by
  have hG : DifferentiableOn ℂ Complex.Gamma Complex.slitPlane := fun z hz =>
    (Complex.differentiableAt_Gamma z (not_negnat z hz)).differentiableWithinAt
  have hdG := hG.deriv Complex.isOpen_slitPlane
  have e : Complex.digamma = fun z => deriv Complex.Gamma z / Complex.Gamma z := by
    funext z; rw [Complex.digamma_def, logDeriv_apply]
  rw [e]
  exact hdG.div hG fun z hz => Complex.Gamma_ne_zero (not_negnat z hz)

lemma psi_real (x : ℝ) (hx : 0 < x) :
    Complex.digamma x = ((deriv (Real.log ∘ Real.Gamma) x : ℝ) : ℂ) := by
  have hxm : ∀ m : ℕ, (x : ℂ) ≠ -m := by
    intro m h
    have := congrArg Complex.re h
    simp at this; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hxm' : ∀ m : ℕ, x ≠ -m := by
    intro m h; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h1 := (Complex.differentiableAt_Gamma _ hxm).hasDerivAt.comp_ofReal
  have h2 := (Real.differentiableAt_Gamma hxm').hasDerivAt.ofReal_comp
  have e : (fun y : ℝ => Complex.Gamma (y : ℂ)) = fun y => ((Real.Gamma y : ℝ) : ℂ) := by
    funext y; exact Complex.Gamma_ofReal y
  rw [e] at h1
  have hu := h1.unique h2
  rw [Complex.digamma_def, logDeriv_apply, hu, Complex.Gamma_ofReal]
  rw [Function.comp_def, deriv.log (Real.differentiableAt_Gamma hxm')
    (Real.Gamma_pos_of_pos hx).ne']
  push_cast; rfl

lemma real_hasSum (x : ℝ) (hx : 0 < x) :
    HasSum (fun n : ℕ => (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + x)))
      (deriv (Real.log ∘ Real.Gamma) x - deriv (Real.log ∘ Real.Gamma) 1) := by
  have hs : Summable (fun n : ℕ => (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + x))) := by
    rw [← Complex.summable_ofReal]
    have := summ_S (x : ℂ) (Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using hx)))
    refine this.congr fun n => ?_
    push_cast; ring
  rw [hs.hasSum_iff_tendsto_nat]
  have := (der_diff_tendsto x hx).const_add
    (deriv (Real.log ∘ Real.Gamma) x - deriv (Real.log ∘ Real.Gamma) 1)
  rw [add_zero] at this
  refine this.congr fun N => ?_
  rw [partial_eq x hx N]

lemma S_real (x : ℝ) (hx : 0 < x) : S x = Complex.digamma x - Complex.digamma 1 := by
  have h := (Complex.hasSum_ofReal.2 (real_hasSum x hx)).tsum_eq
  rw [S, ← Complex.ofReal_one, psi_real x hx, psi_real 1 one_pos, ← Complex.ofReal_sub, ← h]
  congr 1; funext n; push_cast; ring

lemma series (z : ℂ) (hz : z ∈ Complex.slitPlane) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))
      (Complex.digamma z - Complex.digamma 1) := by
  have hA : AnalyticOnNhd ℂ S Complex.slitPlane := diff_S.analyticOnNhd Complex.isOpen_slitPlane
  have hB : AnalyticOnNhd ℂ (fun z => Complex.digamma z - Complex.digamma 1) Complex.slitPlane :=
    (diff_psi.sub_const _).analyticOnNhd Complex.isOpen_slitPlane
  have hpc : IsPreconnected Complex.slitPlane :=
    ((Complex.starConvex_ofReal_slitPlane (x := 1) one_pos).isPathConnected (by simpa using Complex.one_mem_slitPlane)).isConnected.isPreconnected
  have hfr : ∃ᶠ w in 𝓝[≠] (1 : ℂ), S w = Complex.digamma w - Complex.digamma 1 := by
    let u : ℕ → ℂ := fun k => ((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ)
    have hu : Tendsto u atTop (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have : Tendsto (fun k : ℕ => (1 + 1 / ((k : ℝ) + 1) : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at this
        have := (Complex.continuous_ofReal.tendsto 1).comp this
        simpa [u, Function.comp_def] using this
      · refine Eventually.of_forall fun k => ?_
        simp only [u, mem_compl_iff, mem_singleton_iff]
        intro h
        have h' := Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
    refine hu.frequently (Frequently.of_forall fun k => ?_)
    exact S_real _ (by positivity)
  have heq := hA.eqOn_of_preconnected_of_frequently_eq hB hpc Complex.one_mem_slitPlane hfr
  have := (summ_S z hz).hasSum
  have h2 := heq hz
  simp only at h2
  rw [← h2]
  exact this


lemma nonreal_ok (w : ℂ) (hw : w.im ≠ 0) : ∀ m : ℕ, w ≠ -m := by
  intro m h; apply hw; rw [h]; simp

lemma slit_of_im (w : ℂ) (hw : w.im ≠ 0) : w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inr hw)

lemma refl (s : ℂ) (hs : s.im ≠ 0) :
    Complex.digamma ((1 + s) / 2) - Complex.digamma ((1 - s) / 2) =
      Real.pi * Complex.tan (Real.pi * s / 2) := by
  set z := (1 + s) / 2 with hz
  have hz1 : 1 - z = (1 - s) / 2 := by rw [hz]; ring
  have hzi : z.im ≠ 0 := by simp [hz]; exact hs
  have hzi' : (1 - z).im ≠ 0 := by simp; exact hzi
  have hcos : Complex.cos (Real.pi * s / 2) ≠ 0 := by
    rw [Ne, Complex.cos_eq_zero_iff]
    rintro ⟨k, hk⟩
    apply hs
    have : s = 2 * k + 1 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp at hk
      exact hk
    rw [this]; simp
  have hsin : Complex.sin (Real.pi * z) = Complex.cos (Real.pi * s / 2) := by
    rw [show (Real.pi : ℂ) * z = Real.pi * s / 2 + Real.pi / 2 by rw [hz]; ring,
      Complex.sin_add_pi_div_two]
  have hcz : Complex.cos (Real.pi * z) = - Complex.sin (Real.pi * s / 2) := by
    rw [show (Real.pi : ℂ) * z = Real.pi * s / 2 + Real.pi / 2 by rw [hz]; ring,
      Complex.cos_add_pi_div_two]
  have hF : (fun w => Complex.Gamma w * Complex.Gamma (1 - w)) =
      fun w => (Real.pi : ℂ) / Complex.sin (Real.pi * w) := by
    funext w; exact Complex.Gamma_mul_Gamma_one_sub w
  have hG1 := Complex.differentiableAt_Gamma z (nonreal_ok z hzi)
  have hG2 := Complex.differentiableAt_Gamma (1 - z) (nonreal_ok _ hzi')
  have hl : logDeriv (fun w => Complex.Gamma w * Complex.Gamma (1 - w)) z =
      Complex.digamma z - Complex.digamma (1 - z) := by
    have hc : DifferentiableAt ℂ (fun w => Complex.Gamma (1 - w)) z :=
      hG2.comp z ((differentiableAt_const _).sub differentiableAt_id)
    rw [logDeriv_mul (f := Complex.Gamma) (g := fun w => Complex.Gamma (1 - w)) z
      (Complex.Gamma_ne_zero (nonreal_ok z hzi))
      (Complex.Gamma_ne_zero (nonreal_ok _ hzi')) hG1 hc]
    have : logDeriv (fun w => Complex.Gamma (1 - w)) z = - Complex.digamma (1 - z) := by
      have := logDeriv_comp (f := Complex.Gamma) (g := fun w => 1 - w) (x := z) hG2
        ((differentiableAt_const _).sub differentiableAt_id)
      simp only [Function.comp_def] at this
      rw [this]
      have hd : deriv (fun w : ℂ => 1 - w) z = -1 := by
        have := ((hasDerivAt_id z).const_sub (1 : ℂ)).deriv
        simpa using this
      rw [hd, Complex.digamma_def]; ring
    rw [this, Complex.digamma_def]; ring
  have hr : logDeriv (fun w => (Real.pi : ℂ) / Complex.sin (Real.pi * w)) z =
      - Real.pi * Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z) := by
    have hs0 : Complex.sin (Real.pi * z) ≠ 0 := by rw [hsin]; exact hcos
    have hd1 : HasDerivAt (fun w => Complex.sin (Real.pi * w))
        (Complex.cos (Real.pi * z) * Real.pi) z := by
      have := (Complex.hasDerivAt_sin (Real.pi * z)).comp z
        ((hasDerivAt_id z).const_mul (Real.pi : ℂ))
      simpa [Function.comp_def] using this
    have hd2 : HasDerivAt (fun w => (Real.pi : ℂ) / Complex.sin (Real.pi * w)) _ z :=
      (hasDerivAt_const z (Real.pi : ℂ)).div hd1 hs0
    rw [logDeriv_apply, hd2.deriv]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring
  have := hl.symm.trans ((congrArg (fun f => logDeriv f z) hF).trans hr)
  rw [← hz1, this, hsin, hcz, Complex.tan_eq_sin_div_cos]
  ring


noncomputable def fr (n : ℕ) (u : ℝ) : ℝ :=
  2 / ((n : ℝ) + 1) - 2 * ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + u / 4)

lemma fr_lt (n : ℕ) (u1 u2 : ℝ) (h0 : 0 ≤ u1) (h : u1 < u2) : fr n u1 < fr n u2 := by
  unfold fr
  have hA : 0 < ((n : ℝ) + 1 / 4) := by positivity
  have : 2 * ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + u2 / 4) <
      2 * ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + u1 / 4) := by
    apply div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  linarith

lemma im_term (s : ℂ) (n : ℕ) :
    (1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + s / 2) + (1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + (1 - s) / 2))).im
      = (s.im / 2) / (((n : ℝ) + s.re / 2) ^ 2 + (s.im / 2) ^ 2)
        - (s.im / 2) / (((n : ℝ) + (1 - s.re) / 2) ^ 2 + (s.im / 2) ^ 2) := by
  have e1 : (1 / ((n : ℂ) + 1)) = (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) := by push_cast; ring
  rw [e1]
  simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, one_div, Complex.inv_im,
    Complex.normSq_apply, Complex.add_re, Complex.natCast_re, Complex.natCast_im,
    Complex.div_re, Complex.div_im, Complex.one_re, Complex.one_im, Complex.sub_re]
  norm_num
  ring

lemma re_term (s : ℂ) (hs : s.re = 1 / 2) (n : ℕ) :
    (1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + s / 2) + (1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + (1 - s) / 2))).re
      = fr n (s.im ^ 2) := by
  have e1 : (1 / ((n : ℂ) + 1)) = (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) := by push_cast; ring
  rw [e1]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, one_div, Complex.inv_re,
    Complex.normSq_apply, Complex.add_im, Complex.natCast_re, Complex.natCast_im,
    Complex.div_re, Complex.div_im, Complex.one_re, Complex.one_im, Complex.sub_im, hs, fr]
  norm_num
  have hA : 0 < ((n : ℝ) + 1 / 4) := by positivity
  have hB : 0 < ((n : ℝ) + 1 / 4) ^ 2 + s.im ^ 2 / 4 := by positivity
  field_simp
  ring


lemma zero_props (s : ℂ) (hs : s.im ≠ 0) (h0 : OMA.S_mo_134361.expression s = 0) :
    s.re = 1 / 2 ∧ HasSum (fun n : ℕ => fr n (s.im ^ 2))
      (2 * Real.log Real.pi + 2 * Real.eulerMascheroniConstant) := by
  have hsum : Complex.digamma (s / 2) + Complex.digamma ((1 - s) / 2) =
      2 * ((Real.log Real.pi : ℝ) : ℂ) := by
    have := refl s hs
    unfold OMA.S_mo_134361.expression at h0
    linear_combination (-2) * h0 - this
  have hi1 : (s / 2).im ≠ 0 := by simp; exact hs
  have hi2 : ((1 - s) / 2).im ≠ 0 := by simp; exact hs
  have hAB := (series _ (slit_of_im _ hi1)).add (series _ (slit_of_im _ hi2))
  have hval : Complex.digamma (s / 2) - Complex.digamma 1 +
      (Complex.digamma ((1 - s) / 2) - Complex.digamma 1) =
      (((2 * Real.log Real.pi + 2 * Real.eulerMascheroniConstant) : ℝ) : ℂ) := by
    rw [Complex.digamma_one]; push_cast; linear_combination hsum
  rw [hval] at hAB
  have hIm := Complex.imCLM.hasSum hAB
  have hRe := Complex.reCLM.hasSum hAB
  simp only [Complex.imCLM_apply, Complex.ofReal_im, Complex.reCLM_apply,
    Complex.ofReal_re] at hIm hRe
  have hre : s.re = 1 / 2 := by
    by_contra hne
    set κ := s.im * (1 / 2 - s.re)
    have hκ : κ ≠ 0 := mul_ne_zero hs (sub_ne_zero.2 (Ne.symm hne))
    have hpos : ∀ n : ℕ, 0 < κ * (1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + s / 2) +
        (1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + (1 - s) / 2))).im := by
      intro n
      rw [im_term]
      have hN1 : 0 < ((n : ℝ) + s.re / 2) ^ 2 + (s.im / 2) ^ 2 := by
        have : 0 < (s.im / 2) ^ 2 := by positivity
        positivity
      have hN2 : 0 < ((n : ℝ) + (1 - s.re) / 2) ^ 2 + (s.im / 2) ^ 2 := by
        have : 0 < (s.im / 2) ^ 2 := by positivity
        positivity
      have e : κ * ((s.im / 2) / (((n : ℝ) + s.re / 2) ^ 2 + (s.im / 2) ^ 2)
          - (s.im / 2) / (((n : ℝ) + (1 - s.re) / 2) ^ 2 + (s.im / 2) ^ 2)) =
          κ ^ 2 * (2 * (n : ℝ) + 1 / 2) / (2 * ((((n : ℝ) + s.re / 2) ^ 2 + (s.im / 2) ^ 2) *
            (((n : ℝ) + (1 - s.re) / 2) ^ 2 + (s.im / 2) ^ 2))) := by
        field_simp
        ring
      rw [e]
      have : 0 < κ ^ 2 := by positivity
      positivity
    have h2 := hIm.mul_left κ
    rw [mul_zero] at h2
    have := sum_le_hasSum ({0} : Finset ℕ) (fun i _ => (hpos i).le) h2
    simp only [Finset.sum_singleton] at this
    linarith [hpos 0]
  refine ⟨hre, ?_⟩
  refine hRe.congr_fun ?_
  intro n
  exact (re_term s hre n).symm

end P134361

open P134361 in
theorem OMA.solution : type_of% @OMA.S_mo_134361.main := by
  intro s t hs ht _ _ h0s h0t
  obtain ⟨hres, hS⟩ := zero_props s hs h0s
  obtain ⟨hret, hT⟩ := zero_props t ht h0t
  have hsq : t.im ^ 2 = s.im ^ 2 := by
    rcases lt_trichotomy (t.im ^ 2) (s.im ^ 2) with h | h | h
    · exact absurd (hasSum_lt (fun n => (fr_lt n _ _ (sq_nonneg _) h).le)
        (fr_lt 0 _ _ (sq_nonneg _) h) hT hS) (lt_irrefl _)
    · exact h
    · exact absurd (hasSum_lt (fun n => (fr_lt n _ _ (sq_nonneg _) h).le)
        (fr_lt 0 _ _ (sq_nonneg _) h) hS hT) (lt_irrefl _)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · left; exact Complex.ext (by rw [hres, hret]) h
  · right; apply Complex.ext
    · simp [hres, hret]
    · simp [h]

