import OMAStatements.S_mo_439055

/-!
# Proof of MathOverflow #439055

We prove `OMA.S_mo_439055.main` with the explicit constant `C = -PhiB f s 1` using:
1. Scaling `y = t * u` in `innerA` and `innerB` for `t > 0`, differentiating under the integral
   sign (`intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`), so that
   `deriv (innerA f s) t / t^s = PhiA f s t` and `deriv (innerB f s) t / t^s = PhiB f s t`.
2. Integration by parts in `u ∈ [0, 1]` on `u^a (1-u)^a (2a f(tu) + tu f'(tu))`, yielding the
   pointwise ODE `a * PhiA f s t = a * PhiB f s t + t * PhiBp f s t`.
3. Change of variables `t = x + (1 - x) * v` on `0..1` in the outer integrals, differentiation
   with respect to `x ∈ (0, 1)`, and integration by parts in `v ∈ [0, 1]`.
-/

namespace OMA.P_mo_439055

open MeasureTheory Filter intervalIntegral OMA.S_mo_439055
open scoped Topology ContDiff

private lemma intervalIntegrable_rpow_sub {p q : ℝ} (hp : -1 < p) (hq : -1 < q) :
    IntervalIntegrable (fun u : ℝ => u ^ p * (1 - u) ^ q) volume 0 1 := by
  have h1 : IntervalIntegrable (fun u : ℝ => u ^ p * (1 - u) ^ q) volume 0 (1 / 2) := by
    have hr : IntervalIntegrable (fun u : ℝ => u ^ p) volume 0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' hp
    refine hr.mul_continuousOn ?_
    refine ContinuousOn.rpow_const ?_ fun u hu => Or.inl ?_
    · fun_prop
    · rw [Set.uIcc_of_le (by norm_num)] at hu
      linarith [hu.2]
  have h2 : IntervalIntegrable (fun u : ℝ => u ^ p * (1 - u) ^ q) volume (1 / 2) 1 := by
    have hr0 : IntervalIntegrable (fun v : ℝ => v ^ q) volume 0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' hq
    have hr1 : IntervalIntegrable (fun u : ℝ => (1 - u) ^ q) volume (1 / 2) 1 := by
      have h := hr0.comp_sub_left 1
      rw [sub_zero] at h
      have heq : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [heq] at h
      exact h.symm
    refine hr1.continuousOn_mul ?_
    refine ContinuousOn.rpow_const ?_ fun u hu => Or.inl ?_
    · fun_prop
    · rw [Set.uIcc_of_le (by norm_num)] at hu
      linarith [hu.1]
  exact h1.trans h2

private lemma continuous_rpow_weight_mul {f : ℝ → ℝ} (hf : Continuous f) {p q : ℝ}
    (hp : -1 < p) (hq : -1 < q) (t : ℝ) :
    IntervalIntegrable (fun u : ℝ => u ^ p * (1 - u) ^ q * f (t * u)) volume 0 1 := by
  refine (intervalIntegrable_rpow_sub hp hq).mul_continuousOn ?_
  exact (hf.comp (continuous_const.mul continuous_id')).continuousOn

private noncomputable def G (f : ℝ → ℝ) (p q t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, u ^ p * (1 - u) ^ q * f (t * u)

private noncomputable def Gp (f : ℝ → ℝ) (p q t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, u ^ (p + 1) * (1 - u) ^ q * deriv f (t * u)

private lemma hasDerivAt_G {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {p q : ℝ}
    (hp : -1 < p) (hq : -1 < q) (t₀ : ℝ) :
    HasDerivAt (G f p q) (Gp f p q t₀) t₀ := by
  let F : ℝ → ℝ → ℝ := fun t u => u ^ p * (1 - u) ^ q * f (t * u)
  let F' : ℝ → ℝ → ℝ := fun t u => u ^ (p + 1) * (1 - u) ^ q * deriv f (t * u)
  have hf_cont : Continuous f := hf.continuous
  have hfp : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hfp_cont : Continuous (deriv f) := hfp.continuous
  have hcomp_compact : IsCompact (Set.Icc (-(|t₀| + 1)) (|t₀| + 1)) := isCompact_Icc
  have hne : (Set.Icc (-(|t₀| + 1)) (|t₀| + 1)).Nonempty :=
    ⟨0, by constructor <;> linarith [abs_nonneg t₀]⟩
  obtain ⟨y₀, _, hy₀⟩ := hcomp_compact.exists_isMaxOn hne hfp_cont.norm.continuousOn
  let M : ℝ := ‖deriv f y₀‖
  have hs : Metric.ball t₀ 1 ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ one_pos
  have hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (F t) (volume.restrict (Set.uIoc 0 1)) := by
    filter_upwards with t
    rw [Set.uIoc_of_le zero_le_one]
    exact (continuous_rpow_weight_mul hf_cont hp hq t).1.aestronglyMeasurable
  have hF_int : IntervalIntegrable (F t₀) volume 0 1 :=
    continuous_rpow_weight_mul hf_cont hp hq t₀
  have hF'_meas : AEStronglyMeasurable (F' t₀) (volume.restrict (Set.uIoc 0 1)) := by
    rw [Set.uIoc_of_le zero_le_one]
    exact (continuous_rpow_weight_mul hfp_cont (by linarith) hq t₀).1.aestronglyMeasurable
  have h_bound : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 →
      ∀ t ∈ Metric.ball t₀ 1, ‖F' t u‖ ≤ M * (u ^ p * (1 - u) ^ q) := by
    refine ae_of_all _ fun u hu t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hu0 : 0 < u := hu.1
    have hu1 : u ≤ 1 := hu.2
    have htu_mem : t * u ∈ Set.Icc (-(|t₀| + 1)) (|t₀| + 1) := by
      have ht_bd : |t| ≤ |t₀| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        linarith [(abs_sub_abs_le_abs_sub t t₀)]
      have htu_abs : |t * u| ≤ |t₀| + 1 := by
        rw [abs_mul, abs_of_pos hu0]
        nlinarith [abs_nonneg t]
      exact abs_le.mp htu_abs
    have hderiv_bd : ‖deriv f (t * u)‖ ≤ M := hy₀ htu_mem
    have hpow_le : u ^ (p + 1) ≤ u ^ p := by
      rw [Real.rpow_add hu0, Real.rpow_one]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hu0.le p) hu1
    have hpow1_nonneg : 0 ≤ u ^ (p + 1) * (1 - u) ^ q :=
      mul_nonneg (Real.rpow_nonneg hu0.le (p + 1)) (Real.rpow_nonneg (sub_nonneg.mpr hu1) q)
    change ‖u ^ (p + 1) * (1 - u) ^ q * deriv f (t * u)‖ ≤ M * (u ^ p * (1 - u) ^ q)
    rw [norm_mul, Real.norm_of_nonneg hpow1_nonneg]
    calc
      (u ^ (p + 1) * (1 - u) ^ q) * ‖deriv f (t * u)‖
        ≤ (u ^ p * (1 - u) ^ q) * M := by
          gcongr
      _ = M * (u ^ p * (1 - u) ^ q) := by ring
  have hbound_int : IntervalIntegrable (fun u => M * (u ^ p * (1 - u) ^ q)) volume 0 1 :=
    (intervalIntegrable_rpow_sub hp hq).const_mul M
  have h_diff : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 →
      ∀ t ∈ Metric.ball t₀ 1, HasDerivAt (fun x => F x u) (F' t u) t := by
    refine ae_of_all _ fun u hu t _ => ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hu0 : 0 < u := hu.1
    have hlin : HasDerivAt (fun x => x * u) u t := by
      simpa using (hasDerivAt_id t).mul_const u
    have hfc : HasDerivAt (fun x => f (x * u)) (deriv f (t * u) * u) t :=
      ((hf.differentiable (by simp)).differentiableAt.hasDerivAt).comp t hlin
    have hmul := hfc.const_mul (u ^ p * (1 - u) ^ q)
    refine hmul.congr_deriv ?_
    change u ^ p * (1 - u) ^ q * (deriv f (t * u) * u) = u ^ (p + 1) * (1 - u) ^ q * deriv f (t * u)
    rw [Real.rpow_add hu0, Real.rpow_one]
    ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff).2

private noncomputable def Phi (f : ℝ → ℝ) (a p q t : ℝ) : ℝ :=
  2 * a * G f p q t + t * Gp f p q t

private noncomputable def Phip (f : ℝ → ℝ) (a p q t : ℝ) : ℝ :=
  (2 * a + 1) * Gp f p q t + t * Gp (deriv f) (p + 1) q t

private lemma hasDerivAt_Phi {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) {p q : ℝ}
    (hp : -1 < p) (hq : -1 < q) (t₀ : ℝ) :
    HasDerivAt (Phi f a p q) (Phip f a p q t₀) t₀ := by
  have h1 := (hasDerivAt_G hf hp hq t₀).const_mul (2 * a)
  have hfp : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have h2 := (hasDerivAt_id t₀).mul (hasDerivAt_G hfp (p := p + 1) (by linarith) hq t₀)
  have hsum := h1.add h2
  have hfn : (fun y => 2 * a * G f p q y) + id * G (deriv f) (p + 1) q = Phi f a p q := rfl
  rw [hfn] at hsum
  refine hsum.congr_deriv ?_
  change 2 * a * Gp f p q t₀ + (1 * Gp f p q t₀ + t₀ * Gp (deriv f) (p + 1) q t₀) =
    Phip f a p q t₀
  unfold Phip
  ring

private lemma inner_scale {f : ℝ → ℝ} {p q t : ℝ} (ht : 0 < t) :
    (∫ y in (0 : ℝ)..t, y ^ p * (t - y) ^ q * f y) =
      t ^ (p + q + 1) * G f p q t := by
  unfold G
  have h_eq : Set.EqOn
      (fun u : ℝ => t ^ (p + q + 1) * (u ^ p * (1 - u) ^ q * f (t * u)))
      (fun u : ℝ => t * ((t * u) ^ p * (t - t * u) ^ q * f (t * u)))
      (Set.uIcc 0 1) := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hu0 : 0 ≤ u := hu.1
    have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    have hsub : t - t * u = t * (1 - u) := by ring
    dsimp only
    rw [hsub, Real.mul_rpow ht.le hu0, Real.mul_rpow ht.le hu1, Real.rpow_add ht,
      Real.rpow_add ht, Real.rpow_one]
    ring
  have hsmul := intervalIntegral.smul_integral_comp_mul_left
    (f := fun y => y ^ p * (t - y) ^ q * f y) (a := 0) (b := 1) t
  rw [mul_zero, mul_one] at hsmul
  symm
  calc
    t ^ (p + q + 1) * ∫ u in (0 : ℝ)..1, u ^ p * (1 - u) ^ q * f (t * u)
      = ∫ u in (0 : ℝ)..1, t ^ (p + q + 1) * (u ^ p * (1 - u) ^ q * f (t * u)) := by
        rw [← intervalIntegral.integral_const_mul]
    _ = ∫ u in (0 : ℝ)..1, t * ((t * u) ^ p * (t - t * u) ^ q * f (t * u)) :=
        intervalIntegral.integral_congr h_eq
    _ = t * ∫ u in (0 : ℝ)..1, (t * u) ^ p * (t - t * u) ^ q * f (t * u) := by
        rw [intervalIntegral.integral_const_mul]
    _ = ∫ y in (0 : ℝ)..t, y ^ p * (t - y) ^ q * f y := by
        simpa only [smul_eq_mul] using hsmul

private lemma hasDerivAt_inner_gen {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {s p q t : ℝ}
    (hp : -1 < p) (hq : -1 < q) (hpq : p + q = s) (ht : 0 < t) :
    HasDerivAt (fun τ => ∫ y in (0 : ℝ)..τ, y ^ p * (τ - y) ^ q * f y)
      (t ^ s * Phi f ((s + 1) / 2) p q t) t := by
  let a := (s + 1) / 2
  have h2a : p + q + 1 = 2 * a := by simp only [a]; linarith
  have heq : (fun τ => ∫ y in (0 : ℝ)..τ, y ^ p * (τ - y) ^ q * f y) =ᶠ[𝓝 t]
      (fun τ => τ ^ (2 * a) * G f p q τ) := by
    filter_upwards [isOpen_Ioi.eventually_mem ht] with τ hτ
    rw [inner_scale hτ, h2a]
  rw [EventuallyEq.hasDerivAt_iff heq]
  have hpow : HasDerivAt (fun τ => τ ^ (2 * a)) (2 * a * t ^ (2 * a - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hG : HasDerivAt (G f p q) (Gp f p q t) t := hasDerivAt_G hf hp hq t
  refine (hpow.mul hG).congr_deriv ?_
  have hs_eq : 2 * a - 1 = s := by simp only [a]; linarith
  have hpow_mul : t ^ (2 * a) = t * t ^ (2 * a - 1) := by
    conv_lhs => rw [show (2 * a : ℝ) = 1 + (2 * a - 1) by ring, Real.rpow_add ht, Real.rpow_one]
  rw [hs_eq] at hpow_mul ⊢
  unfold Phi
  rw [hpow_mul]
  ring

private lemma deriv_innerA_div {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {s t : ℝ}
    (hs1 : -1 < s) (_hs2 : s < 1) (ht : 0 < t) :
    deriv (innerA f s) t / t ^ s = Phi f (sPlus s) (sPlus s) (sMinus s) t := by
  have hp : -1 < sPlus s := by unfold sPlus; linarith
  have hq : -1 < sMinus s := by unfold sMinus; linarith
  have hpq : sPlus s + sMinus s = s := by unfold sPlus sMinus; ring
  have hd := hasDerivAt_inner_gen hf hp hq hpq ht
  change deriv (fun τ => ∫ y in (0 : ℝ)..τ, y ^ sPlus s * (τ - y) ^ sMinus s * f y) t / t ^ s = _
  rw [hd.deriv]
  have hts : t ^ s ≠ 0 := (Real.rpow_pos_of_pos ht s).ne'
  have ha : (s + 1) / 2 = sPlus s := rfl
  rw [ha]
  field_simp

private lemma deriv_innerB_div {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {s t : ℝ}
    (hs1 : -1 < s) (_hs2 : s < 1) (ht : 0 < t) :
    deriv (innerB f s) t / t ^ s = Phi f (sPlus s) (sMinus s) (sPlus s) t := by
  have hp : -1 < sMinus s := by unfold sMinus; linarith
  have hq : -1 < sPlus s := by unfold sPlus; linarith
  have hpq : sMinus s + sPlus s = s := by unfold sPlus sMinus; ring
  have hd := hasDerivAt_inner_gen hf hp hq hpq ht
  change deriv (fun τ => ∫ y in (0 : ℝ)..τ, y ^ sMinus s * (τ - y) ^ sPlus s * f y) t / t ^ s = _
  rw [hd.deriv]
  have hts : t ^ s ≠ 0 := (Real.rpow_pos_of_pos ht s).ne'
  have ha : (s + 1) / 2 = sPlus s := rfl
  rw [ha]
  field_simp

private lemma ode_Phi {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {s : ℝ}
    (hs1 : -1 < s) (hs2 : s < 1) (t : ℝ) :
    sPlus s * Phi f (sPlus s) (sPlus s) (sMinus s) t =
      sPlus s * Phi f (sPlus s) (sMinus s) (sPlus s) t +
        t * Phip f (sPlus s) (sMinus s) (sPlus s) t := by
  let a := sPlus s
  have ha0 : 0 < a := by unfold a sPlus; linarith
  have ha1 : a < 1 := by unfold a sPlus; linarith
  have hs_minus : sMinus s = a - 1 := by unfold a sPlus sMinus; ring
  rw [hs_minus]
  let H : ℝ → ℝ := fun u => u ^ a * (1 - u) ^ a * (2 * a * f (t * u) + t * u * deriv f (t * u))
  let termB : ℝ → ℝ := fun u =>
    a * (2 * a * u ^ (a - 1) * (1 - u) ^ a * f (t * u) + t * u ^ a * (1 - u) ^ a * deriv f (t * u))
  let termA : ℝ → ℝ := fun u =>
    a * (2 * a * u ^ a * (1 - u) ^ (a - 1) * f (t * u) + t * u ^ (a + 1) * (1 - u) ^ (a - 1) * deriv f (t * u))
  let termBp : ℝ → ℝ := fun u =>
    t * ((2 * a + 1) * u ^ a * (1 - u) ^ a * deriv f (t * u) +
      t * u ^ (a + 1) * (1 - u) ^ a * deriv (deriv f) (t * u))
  let H' : ℝ → ℝ := fun u => termB u - termA u + termBp u
  have hH_cont : ContinuousOn H (Set.Icc 0 1) := by
    have hf0 : Continuous f := hf.continuous
    have hf1 : Continuous (deriv f) := (contDiff_infty_iff_deriv.mp hf).2.continuous
    refine Continuous.continuousOn ?_
    refine ((continuous_id'.rpow_const (fun _ => Or.inr ha0.le)).mul
      ((continuous_const.sub continuous_id').rpow_const (fun _ => Or.inr ha0.le))).mul ?_
    exact (continuous_const.mul (hf0.comp (continuous_const.mul continuous_id'))).add
      ((continuous_const.mul continuous_id').mul (hf1.comp (continuous_const.mul continuous_id')))
  have hH_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt H (H' u) u := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    have h_ua : HasDerivAt (fun x => x ^ a) (a * u ^ (a - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu0.ne')
    have h_1ua : HasDerivAt (fun x => (1 - x) ^ a) (-(a * (1 - u) ^ (a - 1))) u := by
      have hsub : HasDerivAt (fun x => 1 - x) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      have hr := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hu1.ne')).comp u hsub
      refine hr.congr_deriv ?_
      ring
    have h_w : HasDerivAt (fun x => x ^ a * (1 - x) ^ a)
        (a * u ^ (a - 1) * (1 - u) ^ a - a * u ^ a * (1 - u) ^ (a - 1)) u := by
      refine (h_ua.mul h_1ua).congr_deriv ?_
      ring
    have hlin : HasDerivAt (fun x => t * x) t u := by
      simpa using (hasDerivAt_id u).const_mul t
    have hf1 : HasDerivAt (fun x => f (t * x)) (t * deriv f (t * u)) u := by
      have hd := ((hf.differentiable (by simp)).differentiableAt.hasDerivAt).comp u hlin
      exact hd.congr_deriv (by ring)
    have hfp : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
    have hf2 : HasDerivAt (fun x => deriv f (t * x)) (t * deriv (deriv f) (t * u)) u := by
      have hd := ((hfp.differentiable (by simp)).differentiableAt.hasDerivAt).comp u hlin
      exact hd.congr_deriv (by ring)
    have h_g : HasDerivAt (fun x => 2 * a * f (t * x) + t * x * deriv f (t * x))
        ((2 * a + 1) * t * deriv f (t * u) + t ^ 2 * u * deriv (deriv f) (t * u)) u := by
      have h1 := hf1.const_mul (2 * a)
      have h2' := ((hasDerivAt_id u).const_mul t).mul hf2
      refine (h1.add h2').congr_deriv ?_
      simp only [id_eq]
      ring
    refine (h_w.mul h_g).congr_deriv ?_
    have hua_add : u ^ a * u = u ^ (a + 1) := by
      rw [← Real.rpow_add_one hu0.ne']
    have hua_mul : u ^ (a - 1) * u = u ^ a := by
      rw [← Real.rpow_add_one hu0.ne']; ring_nf
    have h1ua_mul : (1 - u) ^ (a - 1) * (1 - u) = (1 - u) ^ a := by
      rw [← Real.rpow_add_one hu1.ne']; ring_nf
    change (a * u ^ (a - 1) * (1 - u) ^ a - a * u ^ a * (1 - u) ^ (a - 1)) *
        (2 * a * f (t * u) + t * u * deriv f (t * u)) +
        u ^ a * (1 - u) ^ a *
          ((2 * a + 1) * t * deriv f (t * u) + t ^ 2 * u * deriv (deriv f) (t * u)) =
      termB u - termA u + termBp u
    unfold termB termA termBp
    calc
      (a * u ^ (a - 1) * (1 - u) ^ a - a * u ^ a * (1 - u) ^ (a - 1)) *
          (2 * a * f (t * u) + t * u * deriv f (t * u)) +
          u ^ a * (1 - u) ^ a *
            ((2 * a + 1) * t * deriv f (t * u) + t ^ 2 * u * deriv (deriv f) (t * u))
        = a * (2 * a * u ^ (a - 1) * (1 - u) ^ a * f (t * u) +
              t * (u ^ (a - 1) * u) * (1 - u) ^ a * deriv f (t * u)) -
            a * (2 * a * u ^ a * (1 - u) ^ (a - 1) * f (t * u) +
              t * (u ^ a * u) * (1 - u) ^ (a - 1) * deriv f (t * u)) +
            t * ((2 * a + 1) * u ^ a * (1 - u) ^ a * deriv f (t * u) +
              t * (u ^ a * u) * (1 - u) ^ a * deriv (deriv f) (t * u)) := by ring
      _ = _ := by rw [hua_add, hua_mul]
  have hfp' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hfpp' : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp hfp').2
  have hf0 : Continuous f := hf.continuous
  have hf1 : Continuous (deriv f) := hfp'.continuous
  have hf2 : Continuous (deriv (deriv f)) := hfpp'.continuous
  have hintB : IntervalIntegrable termB volume 0 1 := by
    have h1 := (continuous_rpow_weight_mul hf0 (by linarith : -1 < a - 1) (by linarith : -1 < a) t).const_mul (2 * a)
    have h2 := (continuous_rpow_weight_mul hf1 (by linarith : -1 < a) (by linarith : -1 < a) t).const_mul t
    have hadd := (h1.add h2).const_mul a
    have heq : (fun u => a * (2 * a * (u ^ (a - 1) * (1 - u) ^ a * f (t * u)) +
        t * (u ^ a * (1 - u) ^ a * deriv f (t * u)))) = termB := by
      ext u; unfold termB; ring
    exact heq ▸ hadd
  have hintA : IntervalIntegrable termA volume 0 1 := by
    have h1 := (continuous_rpow_weight_mul hf0 (by linarith : -1 < a) (by linarith : -1 < a - 1) t).const_mul (2 * a)
    have h2 := (continuous_rpow_weight_mul hf1 (by linarith : -1 < a + 1) (by linarith : -1 < a - 1) t).const_mul t
    have hadd := (h1.add h2).const_mul a
    have heq : (fun u => a * (2 * a * (u ^ a * (1 - u) ^ (a - 1) * f (t * u)) +
        t * (u ^ (a + 1) * (1 - u) ^ (a - 1) * deriv f (t * u)))) = termA := by
      ext u; unfold termA; ring
    exact heq ▸ hadd
  have hintBp : IntervalIntegrable termBp volume 0 1 := by
    have h1 := (continuous_rpow_weight_mul hf1 (by linarith : -1 < a) (by linarith : -1 < a) t).const_mul (2 * a + 1)
    have h2 := (continuous_rpow_weight_mul hf2 (by linarith : -1 < a + 1) (by linarith : -1 < a) t).const_mul t
    have hadd := (h1.add h2).const_mul t
    have heq : (fun u => t * ((2 * a + 1) * (u ^ a * (1 - u) ^ a * deriv f (t * u)) +
        t * (u ^ (a + 1) * (1 - u) ^ a * deriv (deriv f) (t * u)))) = termBp := by
      ext u; unfold termBp; ring
    exact heq ▸ hadd
  have hintH' : IntervalIntegrable H' volume 0 1 := (hintB.sub hintA).add hintBp
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hH_cont hH_deriv hintH'
  have hH0 : H 0 = 0 := by simp [H, Real.zero_rpow ha0.ne']
  have hH1 : H 1 = 0 := by simp [H, Real.zero_rpow ha0.ne']
  rw [hH1, hH0, sub_zero] at hFTC
  have hsplit : (∫ u in (0 : ℝ)..1, H' u) =
      (∫ u in (0 : ℝ)..1, termB u) - (∫ u in (0 : ℝ)..1, termA u) + (∫ u in (0 : ℝ)..1, termBp u) := by
    change ∫ u in (0 : ℝ)..1, termB u - termA u + termBp u = _
    rw [intervalIntegral.integral_add (hintB.sub hintA) hintBp,
      intervalIntegral.integral_sub hintB hintA]
  have hvalB : (∫ u in (0 : ℝ)..1, termB u) = a * Phi f a (a - 1) a t := by
    have h1 : (fun u => termB u) =
        fun u => a * (2 * a * (u ^ (a - 1) * (1 - u) ^ a * f (t * u)) +
          t * (u ^ ((a - 1) + 1) * (1 - u) ^ a * deriv f (t * u))) := by
      ext u; unfold termB; ring_nf
    rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((continuous_rpow_weight_mul hf0 (by linarith) (by linarith) t).const_mul (2 * a))
      ((continuous_rpow_weight_mul hf1 (by linarith) (by linarith) t).const_mul t),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  have hvalA : (∫ u in (0 : ℝ)..1, termA u) = a * Phi f a a (a - 1) t := by
    have h1 : (fun u => termA u) =
        fun u => a * (2 * a * (u ^ a * (1 - u) ^ (a - 1) * f (t * u)) +
          t * (u ^ (a + 1) * (1 - u) ^ (a - 1) * deriv f (t * u))) := by
      ext u; unfold termA; ring_nf
    rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((continuous_rpow_weight_mul hf0 (by linarith) (by linarith) t).const_mul (2 * a))
      ((continuous_rpow_weight_mul hf1 (by linarith) (by linarith) t).const_mul t),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  have hvalBp : (∫ u in (0 : ℝ)..1, termBp u) = t * Phip f a (a - 1) a t := by
    have h1 : (fun u => termBp u) =
        fun u => t * ((2 * a + 1) * (u ^ ((a - 1) + 1) * (1 - u) ^ a * deriv f (t * u)) +
          t * (u ^ (((a - 1) + 1) + 1) * (1 - u) ^ a * deriv (deriv f) (t * u))) := by
      ext u; unfold termBp; ring_nf
    rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((continuous_rpow_weight_mul hf1 (by linarith) (by linarith) t).const_mul (2 * a + 1))
      ((continuous_rpow_weight_mul hf2 (by linarith) (by linarith) t).const_mul t),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  rw [hsplit, hvalB, hvalA, hvalBp] at hFTC
  linarith

private noncomputable def outerInt (W : ℝ → ℝ) (p x : ℝ) : ℝ :=
  ∫ t in x..1, (t - x) ^ p * W t

private lemma outerInt_scale (W : ℝ → ℝ) (p : ℝ) {x : ℝ} (hx1 : x < 1) :
    outerInt W p x = (1 - x) ^ (p + 1) * ∫ v in (0 : ℝ)..1, v ^ p * W (x + (1 - x) * v) := by
  unfold outerInt
  have hc : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.ne'
  have hc_pos : 0 < 1 - x := sub_pos.mpr hx1
  have h_eq : Set.EqOn
      (fun v : ℝ => (1 - x) ^ (p + 1) * (v ^ p * W (x + (1 - x) * v)))
      (fun v : ℝ => (1 - x) * (((x + (1 - x) * v) - x) ^ p * W (x + (1 - x) * v)))
      (Set.uIcc 0 1) := by
    intro v hv
    rw [Set.uIcc_of_le zero_le_one] at hv
    have hv0 : 0 ≤ v := hv.1
    have hsub : (x + (1 - x) * v) - x = (1 - x) * v := by ring
    dsimp only
    rw [hsub, Real.mul_rpow hc_pos.le hv0, Real.rpow_add hc_pos, Real.rpow_one]
    ring
  have hsub := intervalIntegral.smul_integral_comp_add_mul
    (f := fun t => (t - x) ^ p * W t) (a := 0) (b := 1) (c := 1 - x) (d := x)
  rw [mul_zero, add_zero, mul_one, add_sub_cancel] at hsub
  symm
  calc
    (1 - x) ^ (p + 1) * ∫ v in (0 : ℝ)..1, v ^ p * W (x + (1 - x) * v)
      = ∫ v in (0 : ℝ)..1, (1 - x) ^ (p + 1) * (v ^ p * W (x + (1 - x) * v)) := by
        rw [← intervalIntegral.integral_const_mul]
    _ = ∫ v in (0 : ℝ)..1, (1 - x) * (((x + (1 - x) * v) - x) ^ p * W (x + (1 - x) * v)) :=
        intervalIntegral.integral_congr h_eq
    _ = (1 - x) * ∫ v in (0 : ℝ)..1, ((x + (1 - x) * v) - x) ^ p * W (x + (1 - x) * v) := by
        rw [intervalIntegral.integral_const_mul]
    _ = ∫ t in x..1, (t - x) ^ p * W t := by
        simpa only [smul_eq_mul] using hsub

private lemma intervalIntegrable_rpow_mul_cont {W : ℝ → ℝ} (hW : Continuous W) {p : ℝ}
    (hp : -1 < p) (x : ℝ) :
    IntervalIntegrable (fun v : ℝ => v ^ p * W (x + (1 - x) * v)) volume 0 1 := by
  have hr : IntervalIntegrable (fun v : ℝ => v ^ p) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hp
  exact hr.mul_continuousOn (hW.comp (continuous_const.add (continuous_const.mul continuous_id'))).continuousOn

private lemma hasDerivAt_outerInt_param {W W' : ℝ → ℝ}
    (hW_diff : ∀ t, HasDerivAt W (W' t) t) (hW'_cont : Continuous W')
    {p : ℝ} (hp : -1 < p) {x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1) :
    HasDerivAt (fun x => ∫ v in (0 : ℝ)..1, v ^ p * W (x + (1 - x) * v))
      (∫ v in (0 : ℝ)..1, v ^ p * (1 - v) * W' (x₀ + (1 - x₀) * v)) x₀ := by
  have hW_cont : Continuous W := continuous_iff_continuousAt.mpr fun t => (hW_diff t).continuousAt
  let F : ℝ → ℝ → ℝ := fun x v => v ^ p * W (x + (1 - x) * v)
  let F' : ℝ → ℝ → ℝ := fun x v => v ^ p * (1 - v) * W' (x + (1 - x) * v)
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨y₀, _, hy₀⟩ := hcomp.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    hW'_cont.norm.continuousOn
  let M : ℝ := ‖W' y₀‖
  have hs : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 x₀ := isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (F x) (volume.restrict (Set.uIoc 0 1)) := by
    filter_upwards with x
    rw [Set.uIoc_of_le zero_le_one]
    exact (intervalIntegrable_rpow_mul_cont hW_cont hp x).1.aestronglyMeasurable
  have hF_int : IntervalIntegrable (F x₀) volume 0 1 :=
    intervalIntegrable_rpow_mul_cont hW_cont hp x₀
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Set.uIoc 0 1)) := by
    have hr : IntervalIntegrable (fun v : ℝ => v ^ p) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' hp
    have hm : IntervalIntegrable (fun v => v ^ p * ((1 - v) * W' (x₀ + (1 - x₀) * v))) volume 0 1 :=
      hr.mul_continuousOn ((continuous_const.sub continuous_id').mul
        (hW'_cont.comp (continuous_const.add (continuous_const.mul continuous_id')))).continuousOn
    have heq_fn : (fun v => v ^ p * ((1 - v) * W' (x₀ + (1 - x₀) * v))) = F' x₀ := by
      ext v; simp [F', mul_assoc]
    have hi : IntervalIntegrable (F' x₀) volume 0 1 := heq_fn ▸ hm
    rw [Set.uIoc_of_le zero_le_one]
    exact hi.1.aestronglyMeasurable
  have h_bound : ∀ᵐ v ∂volume, v ∈ Set.uIoc (0 : ℝ) 1 →
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, ‖F' x v‖ ≤ M * v ^ p := by
    refine ae_of_all _ fun v hv x hx => ?_
    rw [Set.uIoc_of_le zero_le_one] at hv
    have hv0 : 0 < v := hv.1
    have hv1 : v ≤ 1 := hv.2
    have hpt : x + (1 - x) * v ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · nlinarith [hx.1, hx.2]
      · nlinarith [hx.1, hx.2]
    have hM_bd : ‖W' (x + (1 - x) * v)‖ ≤ M := hy₀ hpt
    have hvp_nonneg : 0 ≤ v ^ p * (1 - v) :=
      mul_nonneg (Real.rpow_nonneg hv0.le p) (sub_nonneg.mpr hv1)
    change ‖v ^ p * (1 - v) * W' (x + (1 - x) * v)‖ ≤ M * v ^ p
    rw [norm_mul, Real.norm_of_nonneg hvp_nonneg]
    calc
      (v ^ p * (1 - v)) * ‖W' (x + (1 - x) * v)‖
        ≤ (v ^ p * 1) * M := by
          gcongr
          linarith
      _ = M * v ^ p := by ring
  have hbound_int : IntervalIntegrable (fun v : ℝ => M * v ^ p) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' hp).const_mul M
  have h_diff : ∀ᵐ v ∂volume, v ∈ Set.uIoc (0 : ℝ) 1 →
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun t => F t v) (F' x v) x := by
    refine ae_of_all _ fun v _ x _ => ?_
    have hlin : HasDerivAt (fun t => t + (1 - t) * v) (1 - v) x := by
      have h1 : HasDerivAt (fun t => (1 - t) * v) (-v) x := by
        simpa using ((hasDerivAt_id x).const_sub (1 : ℝ)).mul_const v
      exact ((hasDerivAt_id x).add h1).congr_deriv (by ring)
    have hW := (hW_diff (x + (1 - x) * v)).comp x hlin
    exact (hW.const_mul (v ^ p)).congr_deriv (by unfold F'; ring)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff).2

private lemma hasDerivAt_outerA {W W' : ℝ → ℝ}
    (hW_diff : ∀ t, HasDerivAt W (W' t) t) (hW'_cont : Continuous W')
    {a : ℝ} (ha0 : 0 < a) {x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1) :
    HasDerivAt (outerInt W a)
      (-a * (1 - x₀) ^ a * ∫ v in (0 : ℝ)..1, v ^ (a - 1) * W (x₀ + (1 - x₀) * v)) x₀ := by
  have hW_cont : Continuous W := continuous_iff_continuousAt.mpr fun t => (hW_diff t).continuousAt
  have heq : outerInt W a =ᶠ[𝓝 x₀]
      fun x => (1 - x) ^ (a + 1) * ∫ v in (0 : ℝ)..1, v ^ a * W (x + (1 - x) * v) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩] with x hx
    exact outerInt_scale W a hx.2
  rw [EventuallyEq.hasDerivAt_iff heq]
  have hpow : HasDerivAt (fun x => (1 - x) ^ (a + 1)) (-(a + 1) * (1 - x₀) ^ a) x₀ := by
    have hsub : HasDerivAt (fun x => 1 - x) (-1) x₀ := by
      simpa using (hasDerivAt_id x₀).const_sub (1 : ℝ)
    have hr := (Real.hasDerivAt_rpow_const (p := a + 1) (Or.inl (sub_pos.mpr hx1).ne')).comp x₀ hsub
    refine hr.congr_deriv ?_
    ring_nf
  have hint := hasDerivAt_outerInt_param hW_diff hW'_cont (by linarith : -1 < a) hx0 hx1
  -- Integration by parts on v^a * (1 - v) * W(x₀ + (1 - x₀) * v) on [0, 1]
  let Gv : ℝ → ℝ := fun v => v ^ a * (1 - v) * W (x₀ + (1 - x₀) * v)
  let t1 : ℝ → ℝ := fun v => a * (v ^ (a - 1) * W (x₀ + (1 - x₀) * v))
  let t2 : ℝ → ℝ := fun v => (a + 1) * (v ^ a * W (x₀ + (1 - x₀) * v))
  let t3 : ℝ → ℝ := fun v => (1 - x₀) * (v ^ a * (1 - v) * W' (x₀ + (1 - x₀) * v))
  have hGv_cont : ContinuousOn Gv (Set.Icc 0 1) := by
    refine Continuous.continuousOn ?_
    exact ((continuous_id'.rpow_const (fun _ => Or.inr ha0.le)).mul
      (continuous_const.sub continuous_id')).mul
      (hW_cont.comp (continuous_const.add (continuous_const.mul continuous_id')))
  have hGv_deriv : ∀ v ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Gv (t1 v - t2 v + t3 v) v := by
    intro v hv
    have hv0 : 0 < v := hv.1
    have h1 : HasDerivAt (fun y => y ^ a * (1 - y)) (a * v ^ (a - 1) - (a + 1) * v ^ a) v := by
      have hp1 := Real.hasDerivAt_rpow_const (p := a) (Or.inl hv0.ne')
      have hs1 : HasDerivAt (fun y => 1 - y) (-1) v := by
        simpa using (hasDerivAt_id v).const_sub (1 : ℝ)
      have hv_eq : v ^ (a - 1) * v = v ^ a := by rw [← Real.rpow_add_one hv0.ne']; ring_nf
      refine (hp1.mul hs1).congr_deriv ?_
      calc
        a * v ^ (a - 1) * (1 - v) + v ^ a * (-1)
          = a * v ^ (a - 1) - a * (v ^ (a - 1) * v) - v ^ a := by ring
        _ = a * v ^ (a - 1) - (a + 1) * v ^ a := by rw [hv_eq]; ring
    have hlin : HasDerivAt (fun y => x₀ + (1 - x₀) * y) (1 - x₀) v := by
      simpa using ((hasDerivAt_id v).const_mul (1 - x₀)).const_add x₀
    have h2 : HasDerivAt (fun y => W (x₀ + (1 - x₀) * y))
        ((1 - x₀) * W' (x₀ + (1 - x₀) * v)) v :=
      ((hW_diff (x₀ + (1 - x₀) * v)).comp v hlin).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    have hv_eq : v ^ (a - 1) * v = v ^ a := by rw [← Real.rpow_add_one hv0.ne']; ring_nf
    change (a * v ^ (a - 1) - (a + 1) * v ^ a) * W (x₀ + (1 - x₀) * v) +
        v ^ a * (1 - v) * ((1 - x₀) * W' (x₀ + (1 - x₀) * v)) = t1 v - t2 v + t3 v
    unfold t1 t2 t3
    ring
  have ht1_int : IntervalIntegrable t1 volume 0 1 :=
    (intervalIntegrable_rpow_mul_cont hW_cont (by linarith) x₀).const_mul a
  have ht2_int : IntervalIntegrable t2 volume 0 1 :=
    (intervalIntegrable_rpow_mul_cont hW_cont (by linarith) x₀).const_mul (a + 1)
  have ht3_int : IntervalIntegrable t3 volume 0 1 := by
    have hr : IntervalIntegrable (fun v : ℝ => v ^ a) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hm : IntervalIntegrable (fun v => v ^ a * ((1 - v) * W' (x₀ + (1 - x₀) * v))) volume 0 1 :=
      hr.mul_continuousOn ((continuous_const.sub continuous_id').mul
        (hW'_cont.comp (continuous_const.add (continuous_const.mul continuous_id')))).continuousOn
    have heq_fn : (fun v => (1 - x₀) * (v ^ a * ((1 - v) * W' (x₀ + (1 - x₀) * v)))) = t3 := by
      ext v; unfold t3; ring
    exact heq_fn ▸ hm.const_mul (1 - x₀)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hGv_cont hGv_deriv
    ((ht1_int.sub ht2_int).add ht3_int)
  have hG0 : Gv 0 = 0 := by simp [Gv, Real.zero_rpow ha0.ne']
  have hG1 : Gv 1 = 0 := by simp [Gv]
  rw [hG1, hG0, sub_zero, intervalIntegral.integral_add (ht1_int.sub ht2_int) ht3_int,
    intervalIntegral.integral_sub ht1_int ht2_int] at hFTC
  have hI1 : (∫ v in (0 : ℝ)..1, t1 v) = a * ∫ v in (0 : ℝ)..1, v ^ (a - 1) * W (x₀ + (1 - x₀) * v) := by
    unfold t1; exact intervalIntegral.integral_const_mul _ _
  have hI2 : (∫ v in (0 : ℝ)..1, t2 v) = (a + 1) * ∫ v in (0 : ℝ)..1, v ^ a * W (x₀ + (1 - x₀) * v) := by
    unfold t2; exact intervalIntegral.integral_const_mul _ _
  have hI3 : (∫ v in (0 : ℝ)..1, t3 v) =
      (1 - x₀) * ∫ v in (0 : ℝ)..1, v ^ a * (1 - v) * W' (x₀ + (1 - x₀) * v) := by
    unfold t3; exact intervalIntegral.integral_const_mul _ _
  rw [hI1, hI2, hI3] at hFTC
  refine (hpow.mul hint).congr_deriv ?_
  have h1x : (1 - x₀) ^ (a + 1) = (1 - x₀) ^ a * (1 - x₀) := by
    rw [Real.rpow_add_one (sub_pos.mpr hx1).ne']
  calc
    -(a + 1) * (1 - x₀) ^ a * (∫ v in (0 : ℝ)..1, v ^ a * W (x₀ + (1 - x₀) * v)) +
        (1 - x₀) ^ (a + 1) * (∫ v in (0 : ℝ)..1, v ^ a * (1 - v) * W' (x₀ + (1 - x₀) * v))
      = (1 - x₀) ^ a * (-(a + 1) * (∫ v in (0 : ℝ)..1, v ^ a * W (x₀ + (1 - x₀) * v)) +
          (1 - x₀) * (∫ v in (0 : ℝ)..1, v ^ a * (1 - v) * W' (x₀ + (1 - x₀) * v))) := by
        rw [h1x]; ring
    _ = (1 - x₀) ^ a * (-a * ∫ v in (0 : ℝ)..1, v ^ (a - 1) * W (x₀ + (1 - x₀) * v)) := by
        congr 1; linarith
    _ = -a * (1 - x₀) ^ a * ∫ v in (0 : ℝ)..1, v ^ (a - 1) * W (x₀ + (1 - x₀) * v) := by ring

private lemma hasDerivAt_outerB {W W' : ℝ → ℝ}
    (hW_diff : ∀ t, HasDerivAt W (W' t) t) (hW'_cont : Continuous W')
    {a : ℝ} (ha0 : 0 < a) {x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1) :
    HasDerivAt (outerInt W (a - 1))
      (-(1 - x₀) ^ (a - 1) * W 1 +
        (1 - x₀) ^ a * ∫ v in (0 : ℝ)..1, v ^ (a - 1) * W' (x₀ + (1 - x₀) * v)) x₀ := by
  have hW_cont : Continuous W := continuous_iff_continuousAt.mpr fun t => (hW_diff t).continuousAt
  have heq : outerInt W (a - 1) =ᶠ[𝓝 x₀]
      fun x => (1 - x) ^ a * ∫ v in (0 : ℝ)..1, v ^ (a - 1) * W (x + (1 - x) * v) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩] with x hx
    simpa [sub_add_cancel] using outerInt_scale W (a - 1) hx.2
  rw [EventuallyEq.hasDerivAt_iff heq]
  have hpow : HasDerivAt (fun x => (1 - x) ^ a) (-a * (1 - x₀) ^ (a - 1)) x₀ := by
    have hsub : HasDerivAt (fun x => 1 - x) (-1) x₀ := by
      simpa using (hasDerivAt_id x₀).const_sub (1 : ℝ)
    have hr := (Real.hasDerivAt_rpow_const (p := a) (Or.inl (sub_pos.mpr hx1).ne')).comp x₀ hsub
    refine hr.congr_deriv ?_
    ring
  have hint := hasDerivAt_outerInt_param hW_diff hW'_cont (by linarith : -1 < a - 1) hx0 hx1
  -- Integration by parts on v^a * W(x₀ + (1 - x₀) * v) on [0, 1]
  let Gv : ℝ → ℝ := fun v => v ^ a * W (x₀ + (1 - x₀) * v)
  let t1 : ℝ → ℝ := fun v => a * (v ^ (a - 1) * W (x₀ + (1 - x₀) * v))
  let t2 : ℝ → ℝ := fun v => (1 - x₀) * (v ^ a * W' (x₀ + (1 - x₀) * v))
  have hGv_cont : ContinuousOn Gv (Set.Icc 0 1) := by
    refine Continuous.continuousOn ?_
    exact (continuous_id'.rpow_const (fun _ => Or.inr ha0.le)).mul
      (hW_cont.comp (continuous_const.add (continuous_const.mul continuous_id')))
  have hGv_deriv : ∀ v ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Gv (t1 v + t2 v) v := by
    intro v hv
    have hv0 : 0 < v := hv.1
    have h1 := Real.hasDerivAt_rpow_const (p := a) (Or.inl hv0.ne')
    have hlin : HasDerivAt (fun y => x₀ + (1 - x₀) * y) (1 - x₀) v := by
      simpa using ((hasDerivAt_id v).const_mul (1 - x₀)).const_add x₀
    have h2 : HasDerivAt (fun y => W (x₀ + (1 - x₀) * y))
        ((1 - x₀) * W' (x₀ + (1 - x₀) * v)) v :=
      ((hW_diff (x₀ + (1 - x₀) * v)).comp v hlin).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    change a * v ^ (a - 1) * W (x₀ + (1 - x₀) * v) +
        v ^ a * ((1 - x₀) * W' (x₀ + (1 - x₀) * v)) = t1 v + t2 v
    unfold t1 t2
    ring
  have ht1_int : IntervalIntegrable t1 volume 0 1 :=
    (intervalIntegrable_rpow_mul_cont hW_cont (by linarith) x₀).const_mul a
  have ht2_int : IntervalIntegrable t2 volume 0 1 :=
    (intervalIntegrable_rpow_mul_cont hW'_cont (by linarith) x₀).const_mul (1 - x₀)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hGv_cont hGv_deriv
    (ht1_int.add ht2_int)
  have hG0 : Gv 0 = 0 := by simp [Gv, Real.zero_rpow ha0.ne']
  have hG1 : Gv 1 = W 1 := by simp [Gv]
  rw [hG1, hG0, sub_zero, intervalIntegral.integral_add ht1_int ht2_int] at hFTC
  have hI1 : (∫ v in (0 : ℝ)..1, t1 v) = a * ∫ v in (0 : ℝ)..1, v ^ (a - 1) * W (x₀ + (1 - x₀) * v) := by
    unfold t1; exact intervalIntegral.integral_const_mul _ _
  have hI2 : (∫ v in (0 : ℝ)..1, t2 v) = (1 - x₀) * ∫ v in (0 : ℝ)..1, v ^ a * W' (x₀ + (1 - x₀) * v) := by
    unfold t2; exact intervalIntegral.integral_const_mul _ _
  rw [hI1, hI2] at hFTC
  -- Also note ∫ v^(a-1)*(1-v)*W' + ∫ v^a*W' = ∫ v^(a-1)*W'
  have hcombine :
      (∫ v in (0 : ℝ)..1, v ^ (a - 1) * (1 - v) * W' (x₀ + (1 - x₀) * v)) +
        (∫ v in (0 : ℝ)..1, v ^ a * W' (x₀ + (1 - x₀) * v)) =
        ∫ v in (0 : ℝ)..1, v ^ (a - 1) * W' (x₀ + (1 - x₀) * v) := by
    have hint_lhs : IntervalIntegrable (fun v => v ^ (a - 1) * (1 - v) * W' (x₀ + (1 - x₀) * v)) volume 0 1 := by
      have hr : IntervalIntegrable (fun v : ℝ => v ^ (a - 1)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hm : IntervalIntegrable (fun v => v ^ (a - 1) * ((1 - v) * W' (x₀ + (1 - x₀) * v))) volume 0 1 :=
        hr.mul_continuousOn ((continuous_const.sub continuous_id').mul
          (hW'_cont.comp (continuous_const.add (continuous_const.mul continuous_id')))).continuousOn
      have heq_fn : (fun v => v ^ (a - 1) * ((1 - v) * W' (x₀ + (1 - x₀) * v))) =
          (fun v => v ^ (a - 1) * (1 - v) * W' (x₀ + (1 - x₀) * v)) := by
        ext v; ring
      exact heq_fn ▸ hm
    have hint_rhs : IntervalIntegrable (fun v => v ^ a * W' (x₀ + (1 - x₀) * v)) volume 0 1 :=
      intervalIntegrable_rpow_mul_cont hW'_cont (by linarith) x₀
    rw [← intervalIntegral.integral_add hint_lhs hint_rhs]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun v hv => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hv
    have hv_eq : v ^ (a - 1) * v = v ^ a := by rw [← Real.rpow_add_one hv.1.ne']; ring_nf
    calc
      v ^ (a - 1) * (1 - v) * W' (x₀ + (1 - x₀) * v) + v ^ a * W' (x₀ + (1 - x₀) * v)
        = (v ^ (a - 1) - v ^ (a - 1) * v + v ^ a) * W' (x₀ + (1 - x₀) * v) := by ring
      _ = v ^ (a - 1) * W' (x₀ + (1 - x₀) * v) := by rw [hv_eq]; ring
  refine (hpow.mul hint).congr_deriv ?_
  have h1x : (1 - x₀) ^ a = (1 - x₀) ^ (a - 1) * (1 - x₀) := by
    rw [← Real.rpow_add_one (sub_pos.mpr hx1).ne']; ring_nf
  calc
    -a * (1 - x₀) ^ (a - 1) * (∫ v in (0 : ℝ)..1, v ^ (a - 1) * W (x₀ + (1 - x₀) * v)) +
        (1 - x₀) ^ a * (∫ v in (0 : ℝ)..1, v ^ (a - 1) * (1 - v) * W' (x₀ + (1 - x₀) * v))
      = (1 - x₀) ^ (a - 1) *
          (-(a * ∫ v in (0 : ℝ)..1, v ^ (a - 1) * W (x₀ + (1 - x₀) * v)) +
            (1 - x₀) * (∫ v in (0 : ℝ)..1, v ^ (a - 1) * (1 - v) * W' (x₀ + (1 - x₀) * v))) := by
        rw [h1x]; ring
    _ = (1 - x₀) ^ (a - 1) * (-W 1 +
          (1 - x₀) * ((∫ v in (0 : ℝ)..1, v ^ (a - 1) * (1 - v) * W' (x₀ + (1 - x₀) * v)) +
            (∫ v in (0 : ℝ)..1, v ^ a * W' (x₀ + (1 - x₀) * v)))) := by
        congr 1; linarith
    _ = (1 - x₀) ^ (a - 1) * (-W 1 + (1 - x₀) * ∫ v in (0 : ℝ)..1, v ^ (a - 1) * W' (x₀ + (1 - x₀) * v)) := by
        rw [hcombine]
    _ = -(1 - x₀) ^ (a - 1) * W 1 +
          (1 - x₀) ^ a * ∫ v in (0 : ℝ)..1, v ^ (a - 1) * W' (x₀ + (1 - x₀) * v) := by
        rw [h1x]; ring

end OMA.P_mo_439055

open MeasureTheory Filter intervalIntegral OMA.S_mo_439055 OMA.P_mo_439055 in
open scoped Topology ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_439055.main := by
  intro f s hf hs1 hs2
  let a := sPlus s
  have ha0 : 0 < a := by unfold a sPlus; linarith
  have ha1 : a < 1 := by unfold a sPlus; linarith
  have hs_minus : sMinus s = a - 1 := by unfold a sPlus sMinus; ring
  let PhiA : ℝ → ℝ := Phi f a (sPlus s) (sMinus s)
  let PhiAp : ℝ → ℝ := Phip f a (sPlus s) (sMinus s)
  let PhiB : ℝ → ℝ := Phi f a (sMinus s) (sPlus s)
  let PhiBp : ℝ → ℝ := Phip f a (sMinus s) (sPlus s)
  refine ⟨-PhiB 1, fun x hx0 hx1 => ?_⟩
  have hPhiA_diff : ∀ t, HasDerivAt PhiA (PhiAp t) t := fun t =>
    hasDerivAt_Phi hf a (by unfold sPlus; linarith) (by unfold sMinus; linarith) t
  have hPhiB_diff : ∀ t, HasDerivAt PhiB (PhiBp t) t := fun t =>
    hasDerivAt_Phi hf a (by unfold sMinus; linarith) (by unfold sPlus; linarith) t
  have hfp : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hfpp : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp hfp).2
  have hGp_cont : ∀ {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {p q : ℝ}, -1 < p → -1 < q →
      Continuous (Gp g p q) := by
    intro g hg p q hp hq
    have hgp : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
    have heq : Gp g p q = G (deriv g) (p + 1) q := rfl
    rw [heq]
    exact continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_G hgp (by linarith) hq t).continuousAt
  have hPhiAp_cont : Continuous PhiAp := by
    have h1 := hGp_cont hf (p := sPlus s) (q := sMinus s) (by unfold sPlus; linarith) (by unfold sMinus; linarith)
    have h2 := hGp_cont hfp (p := sPlus s + 1) (q := sMinus s) (by unfold sPlus; linarith) (by unfold sMinus; linarith)
    exact (continuous_const.mul h1).add (continuous_id'.mul h2)
  have hPhiBp_cont : Continuous PhiBp := by
    have h1 := hGp_cont hf (p := sMinus s) (q := sPlus s) (by unfold sMinus; linarith) (by unfold sPlus; linarith)
    have h2 := hGp_cont hfp (p := sMinus s + 1) (q := sPlus s) (by unfold sMinus; linarith) (by unfold sPlus; linarith)
    exact (continuous_const.mul h1).add (continuous_id'.mul h2)
  have hPhiA_cont : Continuous PhiA :=
    continuous_iff_continuousAt.mpr fun t => (hPhiA_diff t).continuousAt
  have hPhiB_cont : Continuous PhiB :=
    continuous_iff_continuousAt.mpr fun t => (hPhiB_diff t).continuousAt
  have houterA_eq : (fun u => ∫ t in u..(1 : ℝ), ((t - u) ^ (sPlus s) / t ^ s) * deriv (innerA f s) t) =ᶠ[𝓝 x]
      outerInt PhiA a := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩] with u hu
    unfold outerInt
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
    rw [Set.uIoc_of_le hu.2.le] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hu.1 ht.1.le
    rw [mul_comm_div, deriv_innerA_div hf hs1 hs2 ht0]
  have houterB_eq : (fun u => ∫ t in u..(1 : ℝ), ((t - u) ^ (sMinus s) / t ^ s) * deriv (innerB f s) t) =ᶠ[𝓝 x]
      outerInt PhiB (a - 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩] with u hu
    unfold outerInt
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
    rw [Set.uIoc_of_le hu.2.le] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hu.1 ht.1.le
    rw [mul_comm_div, deriv_innerB_div hf hs1 hs2 ht0]
    dsimp only [PhiB, a]
    rw [hs_minus]
  have hdA := hasDerivAt_outerA hPhiA_diff hPhiAp_cont ha0 hx0 hx1
  have hdB := hasDerivAt_outerB hPhiB_diff hPhiBp_cont ha0 hx0 hx1
  have hderivA : deriv (fun u => ∫ t in u..(1 : ℝ), ((t - u) ^ (sPlus s) / t ^ s) * deriv (innerA f s) t) x =
      -a * (1 - x) ^ a * ∫ v in (0 : ℝ)..1, v ^ (a - 1) * PhiA (x + (1 - x) * v) := by
    rw [EventuallyEq.deriv_eq houterA_eq, hdA.deriv]
  have hderivB : deriv (fun u => ∫ t in u..(1 : ℝ), ((t - u) ^ (sMinus s) / t ^ s) * deriv (innerB f s) t) x =
      -(1 - x) ^ (a - 1) * PhiB 1 +
        (1 - x) ^ a * ∫ v in (0 : ℝ)..1, v ^ (a - 1) * PhiBp (x + (1 - x) * v) := by
    rw [EventuallyEq.deriv_eq houterB_eq, hdB.deriv]
  -- Now combine using ode_Phi and the v-FTC
  have h_ode_v : ∀ v : ℝ,
      a * PhiA (x + (1 - x) * v) - x * PhiBp (x + (1 - x) * v) =
        a * PhiB (x + (1 - x) * v) + (1 - x) * v * PhiBp (x + (1 - x) * v) := by
    intro v
    have h := ode_Phi hf hs1 hs2 (x + (1 - x) * v)
    change a * PhiA (x + (1 - x) * v) = a * PhiB (x + (1 - x) * v) +
      (x + (1 - x) * v) * PhiBp (x + (1 - x) * v) at h
    linarith
  -- FTC for v^a * PhiB(x + (1 - x) * v) on [0, 1]
  have hFTC_v : (∫ v in (0 : ℝ)..1,
      v ^ (a - 1) * (a * PhiB (x + (1 - x) * v) + (1 - x) * v * PhiBp (x + (1 - x) * v))) =
      PhiB 1 := by
    let Gv : ℝ → ℝ := fun v => v ^ a * PhiB (x + (1 - x) * v)
    let t1 : ℝ → ℝ := fun v => a * (v ^ (a - 1) * PhiB (x + (1 - x) * v))
    let t2 : ℝ → ℝ := fun v => (1 - x) * (v ^ a * PhiBp (x + (1 - x) * v))
    have hGv_cont : ContinuousOn Gv (Set.Icc 0 1) := by
      refine Continuous.continuousOn ?_
      exact (continuous_id'.rpow_const (fun _ => Or.inr ha0.le)).mul
        (hPhiB_cont.comp (continuous_const.add (continuous_const.mul continuous_id')))
    have hGv_deriv : ∀ v ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Gv (t1 v + t2 v) v := by
      intro v hv
      have h1 := Real.hasDerivAt_rpow_const (p := a) (Or.inl hv.1.ne')
      have hlin : HasDerivAt (fun y => x + (1 - x) * y) (1 - x) v := by
        simpa using ((hasDerivAt_id v).const_mul (1 - x)).const_add x
      have h2 : HasDerivAt (fun y => PhiB (x + (1 - x) * y))
          (PhiBp (x + (1 - x) * v) * (1 - x)) v := by
        simpa only [Function.comp_def] using (hPhiB_diff (x + (1 - x) * v)).comp v hlin
      refine (h1.mul h2).congr_deriv ?_
      unfold t1 t2
      ring
    have ht1_int : IntervalIntegrable t1 volume 0 1 :=
      (intervalIntegrable_rpow_mul_cont hPhiB_cont (by linarith) x).const_mul a
    have ht2_int : IntervalIntegrable t2 volume 0 1 :=
      (intervalIntegrable_rpow_mul_cont hPhiBp_cont (by linarith) x).const_mul (1 - x)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hGv_cont hGv_deriv
      (ht1_int.add ht2_int)
    have hG0 : Gv 0 = 0 := by simp [Gv, Real.zero_rpow ha0.ne']
    have hG1 : Gv 1 = PhiB 1 := by simp [Gv]
    rw [hG1, hG0, sub_zero] at hftc
    refine (Eq.trans ?_ hftc)
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun v hv => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hv
    have hv_eq : v ^ (a - 1) * v = v ^ a := by rw [← Real.rpow_add_one hv.1.ne']; ring_nf
    unfold t1 t2
    calc
      v ^ (a - 1) * (a * PhiB (x + (1 - x) * v) + (1 - x) * v * PhiBp (x + (1 - x) * v))
        = a * (v ^ (a - 1) * PhiB (x + (1 - x) * v)) +
            (1 - x) * ((v ^ (a - 1) * v) * PhiBp (x + (1 - x) * v)) := by ring
      _ = _ := by rw [hv_eq]
  have hint_A : IntervalIntegrable (fun v => v ^ (a - 1) * PhiA (x + (1 - x) * v)) volume 0 1 :=
    intervalIntegrable_rpow_mul_cont hPhiA_cont (by linarith) x
  have hint_Bp : IntervalIntegrable (fun v => v ^ (a - 1) * PhiBp (x + (1 - x) * v)) volume 0 1 :=
    intervalIntegrable_rpow_mul_cont hPhiBp_cont (by linarith) x
  have h_int_comb :
      a * (∫ v in (0 : ℝ)..1, v ^ (a - 1) * PhiA (x + (1 - x) * v)) -
        x * (∫ v in (0 : ℝ)..1, v ^ (a - 1) * PhiBp (x + (1 - x) * v)) = PhiB 1 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hint_A.const_mul a) (hint_Bp.const_mul x)]
    rw [← hFTC_v]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun v _ => ?_)
    have h := h_ode_v v
    calc
      a * (v ^ (a - 1) * PhiA (x + (1 - x) * v)) - x * (v ^ (a - 1) * PhiBp (x + (1 - x) * v))
        = v ^ (a - 1) * (a * PhiA (x + (1 - x) * v) - x * PhiBp (x + (1 - x) * v)) := by ring
      _ = v ^ (a - 1) * (a * PhiB (x + (1 - x) * v) + (1 - x) * v * PhiBp (x + (1 - x) * v)) := by
          rw [h]
  unfold transformA transformB homogZ
  rw [hderivA, hderivB, hs_minus]
  have hx_pow : x ^ a = x ^ (a - 1) * x := by
    rw [← Real.rpow_add_one hx0.ne']; ring_nf
  have h1x_pow : (1 - x) ^ a = (1 - x) ^ (a - 1) * (1 - x) := by
    rw [← Real.rpow_add_one (sub_pos.mpr hx1).ne']; ring_nf
  change x ^ (a - 1) * (-a * (1 - x) ^ a * ∫ v in (0 : ℝ)..1, v ^ (a - 1) * PhiA (x + (1 - x) * v)) -
      -x ^ a * (-(1 - x) ^ (a - 1) * PhiB 1 +
        (1 - x) ^ a * ∫ v in (0 : ℝ)..1, v ^ (a - 1) * PhiBp (x + (1 - x) * v)) =
    -PhiB 1 * (x ^ (a - 1) * (1 - x) ^ (a - 1))
  calc
    x ^ (a - 1) * (-a * (1 - x) ^ a * ∫ v in (0 : ℝ)..1, v ^ (a - 1) * PhiA (x + (1 - x) * v)) -
        -x ^ a * (-(1 - x) ^ (a - 1) * PhiB 1 +
          (1 - x) ^ a * ∫ v in (0 : ℝ)..1, v ^ (a - 1) * PhiBp (x + (1 - x) * v))
      = -x ^ (a - 1) * (1 - x) ^ a *
          (a * (∫ v in (0 : ℝ)..1, v ^ (a - 1) * PhiA (x + (1 - x) * v)) -
            x * (∫ v in (0 : ℝ)..1, v ^ (a - 1) * PhiBp (x + (1 - x) * v))) -
          (x ^ (a - 1) * x) * (1 - x) ^ (a - 1) * PhiB 1 := by
        rw [hx_pow]; ring
    _ = -x ^ (a - 1) * ((1 - x) ^ (a - 1) * (1 - x)) * PhiB 1 -
          (x ^ (a - 1) * x) * (1 - x) ^ (a - 1) * PhiB 1 := by
        rw [h_int_comb, h1x_pow]
    _ = -PhiB 1 * (x ^ (a - 1) * (1 - x) ^ (a - 1)) := by ring
