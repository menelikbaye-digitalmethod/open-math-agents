import OMAStatements.S_mo_330067
import Mathlib

/-
Proof of the bound, for every real `s > 0`, `s ≠ 1` and every real `x > 0`.

Step 1 (analytic continuation). For complex `s` put
`P M s = (1 - s) * ∑_{n ≤ M} n^(-s) - M^(1 - s)`. Its increments
`e m s = P (m + 2) s - P (m + 1) s` are entire in `s` and, by the mean value inequality applied
twice, bounded by `‖1 - s‖ * ‖s‖ * (m + 1)^(-Re s - 1)`. Hence `P M s` converges for `Re s > 0`
and the limit `-s + ∑' m, e m s` is holomorphic there (a locally uniformly convergent series of
holomorphic functions). For `Re s > 1` the limit is `(1 - s) * ζ(s)`, by the Dirichlet series of
`ζ` and `M^(1 - s) → 0`. Mathlib's entire function `riemannZeta₁ s = (s - 1) * ζ(s)` therefore
agrees with `s - ∑' m, e m s` near `2`, hence on the whole half plane `Re s > 0` by the identity
theorem. For real `s > 0`, `s ≠ 1` this gives
`∑_{n ≤ M} n^(-s) - M^(1 - s)/(1 - s) → ζ(s)` as `M → ∞` (`tendsto_real`).

Step 2 (convexity). The trapezoid inequality
`(b^(1-s) - a^(1-s))/(1-s) ≤ (b - a) * (a^(-s) + b^(-s))/2` for `0 < a ≤ b` (`hh`) follows from
the tangent line inequality for `t ↦ t^(-s)` (`tangent`) by a monotonicity argument.

Step 3. With `N = ⌊x⌋₊`, summing the trapezoid inequality over `[m, m+1]` for `N + 1 ≤ m < M`
and letting `M → ∞` gives
`∑_{n ≤ N} n^(-s) + (N+1)^(-s)/2 - (N+1)^(1-s)/(1-s) ≤ ζ(s)`; one more trapezoid inequality on
`[x, N+1]`, an interval of length at most `1`, replaces `N + 1` by `x`.
-/

open Filter Topology

namespace MO330067


noncomputable def e (m : ℕ) (s : ℂ) : ℂ :=
  (1 - s) * ((m + 2 : ℕ) : ℂ) ^ (-s) - ((m + 2 : ℕ) : ℂ) ^ (1 - s) + ((m + 1 : ℕ) : ℂ) ^ (1 - s)

noncomputable def P (M : ℕ) (s : ℂ) : ℂ :=
  (1 - s) * ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s) - (M : ℂ) ^ (1 - s)

lemma P_succ (K : ℕ) (s : ℂ) : P (K + 1) s = -s + ∑ k ∈ Finset.range K, e k s := by
  induction K with
  | zero => simp [P]
  | succ K ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    simp only [P, e]
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    ring_nf

lemma hasDerivAt_ofReal_cpow (c : ℂ) (u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (u : ℂ) ^ (c - 1)) u := by
  have h := ((hasDerivAt_id (u : ℂ)).cpow_const (c := c)
    (Complex.ofReal_mem_slitPlane.mpr hu)).comp_ofReal
  simpa using h

lemma key (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : 0 < s.re) :
    ‖(1 - s) * ((a + 1 : ℝ) : ℂ) ^ (-s) - ((a + 1 : ℝ) : ℂ) ^ (1 - s) + (a : ℂ) ^ (1 - s)‖
      ≤ ‖1 - s‖ * ‖s‖ * a ^ (-s.re - 1) := by
  have hI : Convex ℝ (Set.Icc a (a + 1)) := convex_Icc _ _
  have hr : (a + 1) ∈ Set.Icc a (a + 1) := ⟨by linarith, le_refl _⟩
  have hl : a ∈ Set.Icc a (a + 1) := ⟨le_refl _, by linarith⟩
  have h1 : ∀ t ∈ Set.Icc a (a + 1),
      ‖((a + 1 : ℝ) : ℂ) ^ (-s) - (t : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
    intro t ht
    have hb : ∀ u ∈ Set.Icc a (a + 1), ‖-s * (u : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
      intro u hu
      have hu0 : 0 < u := ha.trans_le hu.1
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      have : (-s - 1).re = -s.re - 1 := by simp
      rw [this]
      exact mul_le_mul_of_nonneg_left
        (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith) (Set.mem_Ioi.mpr ha)
          (Set.mem_Ioi.mpr hu0) hu.1) (norm_nonneg _)
    have h := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y : ℝ => (y : ℂ) ^ (-s)) (f' := fun u : ℝ => -s * (u : ℂ) ^ (-s - 1))
      (fun u hu => (hasDerivAt_ofReal_cpow (-s) u (ha.trans_le hu.1)).hasDerivWithinAt) hb ht hr
    have h2 : ‖a + 1 - t‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h3 : 0 ≤ ‖s‖ * a ^ (-s.re - 1) := by positivity
    calc ‖((a + 1 : ℝ) : ℂ) ^ (-s) - (t : ℂ) ^ (-s)‖
        ≤ ‖s‖ * a ^ (-s.re - 1) * ‖a + 1 - t‖ := h
      _ ≤ ‖s‖ * a ^ (-s.re - 1) * 1 := mul_le_mul_of_nonneg_left h2 h3
      _ = _ := mul_one _
  have hg : ∀ t ∈ Set.Icc a (a + 1), HasDerivWithinAt
      (fun y : ℝ => (y : ℂ) ^ (1 - s) - (1 - s) * ((a + 1 : ℝ) : ℂ) ^ (-s) * (y : ℂ))
      ((1 - s) * (t : ℂ) ^ (-s) - (1 - s) * ((a + 1 : ℝ) : ℂ) ^ (-s)) (Set.Icc a (a + 1)) t := by
    intro t ht
    have ht0 : 0 < t := ha.trans_le ht.1
    have h := (hasDerivAt_ofReal_cpow (1 - s) t ht0).fun_sub
      (((hasDerivAt_id t).ofReal_comp).const_mul ((1 - s) * ((a + 1 : ℝ) : ℂ) ^ (-s)))
    have e1 : (1 - s - 1) = -s := by ring
    rw [e1] at h
    simpa using h.hasDerivWithinAt
  have hgb : ∀ t ∈ Set.Icc a (a + 1),
      ‖(1 - s) * (t : ℂ) ^ (-s) - (1 - s) * ((a + 1 : ℝ) : ℂ) ^ (-s)‖
        ≤ ‖1 - s‖ * (‖s‖ * a ^ (-s.re - 1)) := by
    intro t ht
    rw [← mul_sub, norm_mul, norm_sub_rev ((t : ℂ) ^ (-s))]
    exact mul_le_mul_of_nonneg_left (h1 t ht) (norm_nonneg _)
  have h := hI.norm_image_sub_le_of_norm_hasDerivWithin_le hg hgb hl hr
  have h3 : ‖(a + 1 : ℝ) - a‖ = 1 := by simp
  rw [h3, mul_one] at h
  have e2 : (1 - s) * ((a + 1 : ℝ) : ℂ) ^ (-s) - ((a + 1 : ℝ) : ℂ) ^ (1 - s) + (a : ℂ) ^ (1 - s)
      = -((((a + 1 : ℝ) : ℂ) ^ (1 - s) - (1 - s) * ((a + 1 : ℝ) : ℂ) ^ (-s) * ((a + 1 : ℝ) : ℂ))
        - ((a : ℂ) ^ (1 - s) - (1 - s) * ((a + 1 : ℝ) : ℂ) ^ (-s) * (a : ℂ))) := by
    push_cast; ring
  rw [e2, norm_neg]
  exact h.trans_eq (by ring)

lemma summable_aux (p : ℝ) (hp : 0 < p) :
    Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-p - 1)) := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ (-p - 1)) := Real.summable_nat_rpow.mpr (by linarith)
  exact (summable_nat_add_iff 1).mpr h

lemma e_bound (m : ℕ) (s : ℂ) (hs : 0 < s.re) :
    ‖e m s‖ ≤ ‖1 - s‖ * ‖s‖ * ((m + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
  have h := key ((m + 1 : ℕ) : ℝ) (by positivity) s hs
  have e1 : (((((m + 1 : ℕ) : ℝ) + 1 : ℝ)) : ℂ) = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
  have e2 : ((((m + 1 : ℕ) : ℝ)) : ℂ) = ((m + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [e1, e2] at h
  exact h

lemma e_differentiable (m : ℕ) : Differentiable ℂ (e m) := by
  have h2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (m + 1))
  have h1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
  unfold e
  exact ((((differentiable_const 1).sub differentiable_id).mul
    ((differentiable_id.neg).const_cpow (Or.inl h2))).sub
    (((differentiable_const 1).sub differentiable_id).const_cpow (Or.inl h2))).add
    (((differentiable_const 1).sub differentiable_id).const_cpow (Or.inl h1))

lemma tsum_e_differentiableOn (δ R : ℝ) (hδ : 0 < δ) :
    DifferentiableOn ℂ (fun s => ∑' m, e m s) ({s : ℂ | δ < s.re} ∩ Metric.ball 0 R) := by
  have hU : IsOpen ({s : ℂ | δ < s.re} ∩ Metric.ball (0 : ℂ) R) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  refine Complex.differentiableOn_tsum_of_summable_norm
    (u := fun m : ℕ => (1 + R) * R * ((m + 1 : ℕ) : ℝ) ^ (-δ - 1))
    ((summable_aux δ hδ).mul_left _) (fun m => (e_differentiable m).differentiableOn) hU ?_
  rintro m w ⟨hw1, hw2⟩
  have hw1' : δ < w.re := hw1
  have hw2' : ‖w‖ < R := by simpa using hw2
  have hw3 : ‖w‖ ≤ R := hw2'.le
  have hR : 0 ≤ R := (norm_nonneg w).trans hw3
  have h1 : ‖1 - w‖ ≤ 1 + R := by
    calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ 1 + R := by simp; linarith
  have h2 : ((m + 1 : ℕ) : ℝ) ^ (-w.re - 1) ≤ ((m + 1 : ℕ) : ℝ) ^ (-δ - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
      (by linarith)
  calc ‖e m w‖ ≤ ‖1 - w‖ * ‖w‖ * ((m + 1 : ℕ) : ℝ) ^ (-w.re - 1) :=
        e_bound m w (hδ.trans hw1')
    _ ≤ (1 + R) * R * ((m + 1 : ℕ) : ℝ) ^ (-δ - 1) := by gcongr

lemma tendsto_P_of_one_lt (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun M => P M s) atTop (𝓝 ((1 - s) * riemannZeta s)) := by
  have hsum : HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have h := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
    simp only [Nat.cast_add, Nat.cast_one] at h
    exact h.hasSum
  have h1 : Tendsto (fun M : ℕ => ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)) atTop
      (𝓝 (riemannZeta s)) := by
    refine hsum.tendsto_sum_nat.congr fun M => ?_
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
      simp [Complex.cpow_neg]
  have h2 : Tendsto (fun M : ℕ => (M : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (tendsto_rpow_neg_atTop (y := s.re - 1) (by linarith)).comp
      tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    rw [Function.comp_apply, Complex.norm_natCast_cpow_of_pos hM]
    congr 1
    simp
  have := (h1.const_mul (1 - s)).sub h2
  simpa [P] using this

lemma summable_e (s : ℂ) (hs : 0 < s.re) : Summable (fun m => e m s) :=
  Summable.of_norm_bounded ((summable_aux s.re hs).mul_left (‖1 - s‖ * ‖s‖))
    (fun m => e_bound m s hs)

lemma tendsto_P (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun M => P M s) atTop (𝓝 (-s + ∑' m, e m s)) := by
  have h := ((summable_e s hs).hasSum.tendsto_sum_nat).const_add (-s)
  have h' : Tendsto (fun K => P (K + 1) s) atTop (𝓝 (-s + ∑' m, e m s)) :=
    h.congr fun K => (P_succ K s).symm
  exact (tendsto_add_atTop_iff_nat 1).mp h'

lemma eq_of_one_lt (s : ℂ) (hs : 1 < s.re) : -s + ∑' m, e m s = (1 - s) * riemannZeta s :=
  tendsto_nhds_unique (tendsto_P s (by linarith)) (tendsto_P_of_one_lt s hs)

lemma eq_all (s : ℂ) (hs : 0 < s.re) : -s + ∑' m, e m s = -riemannZeta₁ s := by
  set δ : ℝ := min s.re 1 / 2 with hδdef
  set R : ℝ := ‖s‖ + 3 with hRdef
  have hm : 0 < min s.re 1 := lt_min hs one_pos
  have hδ : 0 < δ := by positivity
  have hUo : IsOpen ({w : ℂ | δ < w.re} ∩ Metric.ball (0 : ℂ) R) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hUc : IsPreconnected ({w : ℂ | δ < w.re} ∩ Metric.ball (0 : ℂ) R) :=
    ((convex_halfSpace_re_gt δ).inter (convex_ball 0 R)).isPreconnected
  have hf : AnalyticOnNhd ℂ (fun w => -w + ∑' m, e m w)
      ({w : ℂ | δ < w.re} ∩ Metric.ball (0 : ℂ) R) :=
    (differentiableOn_id.neg.add (tsum_e_differentiableOn δ R hδ)).analyticOnNhd hUo
  have hg : AnalyticOnNhd ℂ (fun w => -riemannZeta₁ w)
      ({w : ℂ | δ < w.re} ∩ Metric.ball (0 : ℂ) R) :=
    (differentiable_riemannZeta₁.neg.differentiableOn).analyticOnNhd hUo
  have hδ1 : δ ≤ 1 / 2 := by
    have : min s.re 1 ≤ 1 := min_le_right _ _
    rw [hδdef]; linarith
  have hδs : δ < s.re := by
    have : min s.re 1 ≤ s.re := min_le_left _ _
    rw [hδdef]; linarith
  have h2 : (2 : ℂ) ∈ {w : ℂ | δ < w.re} ∩ Metric.ball (0 : ℂ) R := by
    refine ⟨?_, ?_⟩
    · show δ < (2 : ℂ).re
      simp; linarith
    · rw [mem_ball_zero_iff, hRdef]
      have : ‖(2 : ℂ)‖ = 2 := by simp
      rw [this]; linarith [norm_nonneg s]
  have hsU : s ∈ {w : ℂ | δ < w.re} ∩ Metric.ball (0 : ℂ) R := by
    refine ⟨hδs, ?_⟩
    rw [mem_ball_zero_iff, hRdef]; linarith
  have hev : (fun w => -w + ∑' m, e m w) =ᶠ[𝓝 (2 : ℂ)] (fun w => -riemannZeta₁ w) := by
    have hn : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hn] with w hw
    have hw' : 1 < w.re := hw
    have hw1 : w ≠ 1 := by
      rintro rfl
      simp at hw'
    have hw2 : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
    show -w + ∑' m, e m w = -riemannZeta₁ w
    rw [eq_of_one_lt w hw', riemannZeta_eq_inv_sub_mul hw1]
    field_simp
    ring
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hUc h2 hev hsU

lemma tendsto_real (s : ℝ) (hs : 0 < s) (hs1 : s ≠ 1) :
    Tendsto (fun M : ℕ => ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-s) - (M : ℝ) ^ (1 - s) / (1 - s))
      atTop (𝓝 (riemannZeta s).re) := by
  have hsc : (s : ℂ) ≠ 1 := by exact_mod_cast hs1
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hsre : 0 < (s : ℂ).re := by simpa using hs
  have h := tendsto_P (s : ℂ) hsre
  rw [eq_all (s : ℂ) hsre] at h
  have hz : -riemannZeta₁ (s : ℂ) = ((1 - s : ℝ) : ℂ) * riemannZeta s := by
    rw [riemannZeta_eq_inv_sub_mul hsc]
    have : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hsc
    push_cast
    field_simp
    ring
  rw [hz] at h
  have c1 : ∀ (n : ℕ) (y : ℝ), (((n : ℝ) ^ y : ℝ) : ℂ) = (n : ℂ) ^ (y : ℂ) := by
    intro n y
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
    simp
  have hP : ∀ M : ℕ, P M (s : ℂ) =
      (((1 - s) * ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-s) - (M : ℝ) ^ (1 - s) : ℝ) : ℂ) := by
    intro M
    simp only [P]
    push_cast
    simp only [c1]
    push_cast
    rfl
  have h' := (Complex.continuous_re.tendsto _).comp h
  have h'' : Tendsto (fun M : ℕ => (1 - s) * ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-s)
      - (M : ℝ) ^ (1 - s)) atTop (𝓝 ((1 - s) * (riemannZeta s).re)) := by
    have e3 : (((1 - s : ℝ) : ℂ) * riemannZeta s).re = (1 - s) * (riemannZeta s).re :=
      Complex.re_ofReal_mul _ _
    rw [← e3]
    refine h'.congr fun M => ?_
    rw [Function.comp_apply, hP M, Complex.ofReal_re]
  have h3 := h''.div_const (1 - s)
  rw [mul_div_cancel_left₀ _ h1s] at h3
  refine h3.congr fun M => ?_
  field_simp

lemma tangent (s : ℝ) (hs : 0 < s) (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    t ^ (-s) - s * t ^ (-s - 1) * (a - t) ≤ a ^ (-s) := by
  have htp : 0 < t ^ (-s) := Real.rpow_pos_of_pos ht _
  have h1 : a ^ (-s) = t ^ (-s) * (a / t) ^ (-s) := by
    rw [Real.div_rpow ha.le ht.le]
    field_simp
  have h2 : 1 - s * (a / t - 1) ≤ (a / t) ^ (-s) := by
    have hpos : 0 < a / t := div_pos ha ht
    rw [Real.rpow_def_of_pos hpos]
    have h := Real.add_one_le_exp (Real.log (a / t) * -s)
    have hl := Real.log_le_sub_one_of_pos hpos
    nlinarith [mul_le_mul_of_nonneg_left hl hs.le]
  have h3 : t ^ (-s - 1) = t ^ (-s) / t := Real.rpow_sub_one ht.ne' _
  have h4 : t ^ (-s) - s * (t ^ (-s) / t) * (a - t) = t ^ (-s) * (1 - s * (a / t - 1)) := by
    field_simp
  rw [h1, h3, h4]
  exact mul_le_mul_of_nonneg_left h2 htp.le

lemma hh (s : ℝ) (hs : 0 < s) (hs1 : s ≠ 1) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) ≤ (b - a) * (a ^ (-s) + b ^ (-s)) / 2 := by
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hd : ∀ t, 0 < t → HasDerivAt
      (fun t : ℝ => (t - a) * (a ^ (-s) + t ^ (-s)) / 2 - (t ^ (1 - s) - a ^ (1 - s)) / (1 - s))
      ((a ^ (-s) - t ^ (-s) - s * t ^ (-s - 1) * (t - a)) / 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ => x ^ (-s)) (-s * t ^ (-s - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have h2 : HasDerivAt (fun x : ℝ => x ^ (1 - s)) ((1 - s) * t ^ (1 - s - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have e1 : (1 - s - 1) = -s := by ring
    rw [e1] at h2
    have h3 := ((((hasDerivAt_id' t).sub_const a).fun_mul (h1.const_add (a ^ (-s)))).div_const
      2).fun_sub ((h2.sub_const (a ^ (1 - s))).div_const (1 - s))
    refine h3.congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn
      (fun t : ℝ => (t - a) * (a ^ (-s) + t ^ (-s)) / 2 - (t ^ (1 - s) - a ^ (1 - s)) / (1 - s))
      (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · exact fun t ht => (hd t (ha.trans_le ht.1)).continuousAt.continuousWithinAt
    · exact fun t ht =>
        (hd t (ha.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 < t := ha.trans_le (interior_subset ht).1
      rw [(hd t ht0).deriv]
      have := tangent s hs a t ha ht0
      apply div_nonneg _ (by norm_num)
      linarith
  have h := hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  simp only [sub_self, zero_mul, zero_div] at h
  linarith

theorem main_real (s x : ℝ) (hs : 0 < s) (hs1 : s ≠ 1) (hx : 0 < x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 1 / (n : ℝ) ^ s
      ≤ (riemannZeta s).re - 1 / ((s - 1) * x ^ (s - 1)) + 1 / (2 * x ^ s) := by
  set N := ⌊x⌋₊ with hN
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx.le
  have hxN : x < N + 1 := Nat.lt_floor_add_one x
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hs1' : (s - 1) ≠ 0 := sub_ne_zero.mpr hs1
  have hQ : ∀ M : ℕ, N + 1 ≤ M →
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-s) + ((N + 1 : ℕ) : ℝ) ^ (-s) / 2
        - ((N + 1 : ℕ) : ℝ) ^ (1 - s) / (1 - s) + (M : ℝ) ^ (-s) / 2
      ≤ ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-s) - (M : ℝ) ^ (1 - s) / (1 - s) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      linarith
    | succ M hM ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      have h := hh s hs hs1 (M : ℝ) ((M + 1 : ℕ) : ℝ) hM0 (by push_cast; linarith)
      have e : (((M + 1 : ℕ) : ℝ) - (M : ℝ)) = 1 := by push_cast; ring
      rw [e, one_mul, sub_div] at h
      linarith
  have hlim := tendsto_real s hs hs1
  have hL : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-s) + ((N + 1 : ℕ) : ℝ) ^ (-s) / 2
        - ((N + 1 : ℕ) : ℝ) ^ (1 - s) / (1 - s) ≤ (riemannZeta s).re := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (N + 1)] with M hM
    have h := hQ M hM
    have hpos : 0 ≤ (M : ℝ) ^ (-s) / 2 := by positivity
    linarith
  have hxb : x ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h5 := hh s hs hs1 x ((N + 1 : ℕ) : ℝ) hx hxb
  have h6 : (((N + 1 : ℕ) : ℝ) - x) * (x ^ (-s) + ((N + 1 : ℕ) : ℝ) ^ (-s)) / 2
      ≤ (x ^ (-s) + ((N + 1 : ℕ) : ℝ) ^ (-s)) / 2 := by
    have hp : 0 ≤ x ^ (-s) + ((N + 1 : ℕ) : ℝ) ^ (-s) := by positivity
    have hle : ((N + 1 : ℕ) : ℝ) - x ≤ 1 := by push_cast; linarith
    nlinarith
  rw [sub_div] at h5
  have e1 : ∀ n : ℕ, 1 / (n : ℝ) ^ s = (n : ℝ) ^ (-s) := fun n => by
    rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]
  have hxp : x ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have e2 : 1 / ((s - 1) * x ^ (s - 1)) = -(x ^ (1 - s) / (1 - s)) := by
    have h7 : x ^ (1 - s) = (x ^ (s - 1))⁻¹ := by
      rw [← Real.rpow_neg hx.le]
      congr 1
      ring
    rw [h7]
    field_simp
    ring
  have e3 : 1 / (2 * x ^ s) = x ^ (-s) / 2 := by
    rw [Real.rpow_neg hx.le]
    field_simp
  simp only [e1]
  rw [e2, e3]
  linarith

end MO330067

theorem OMA.solution : type_of% @OMA.S_mo_330067.main := by
  intro s x hs hs1 hx
  exact MO330067.main_real s x hs hs1 hx
