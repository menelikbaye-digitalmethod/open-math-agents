import OMAStatements.S_mo_490808

/-!
The counterexample is zero for nonpositive input. At a positive input x it is
exp(−1/(32x)) cos(π/x). Every derivative extends to zero at the origin.

If g approximates this function at reciprocal arguments, then multiplying
g(z) by exp(z/32) gives values close to alternating signs at the positive
integers. The operator sending h(z) to (h(z) − h(z + 1))/2 preserves this
approximation for arbitrarily many iterations.

Cauchy's derivative estimate on a disk of radius one gives a factor of one
half for each iteration, at the cost of two units of radius. On the disk
of radius 2m centered at 2m the weighted function grows at most as exp(m/4)
times a constant. Consequently its mth difference at 2m tends to zero.
-/

open Filter Metric Polynomial Set
open scoped ContDiff Topology

namespace OMA.EntireApproximation

noncomputable def wave (b : ℝ) (p : ℝ[X]) (c x : ℝ) : ℝ :=
  p.eval x⁻¹ * expNegInvGlue x * Real.cos (b * x⁻¹ + c)

private lemma wave_derivative (b : ℝ) (p : ℝ[X]) (c x : ℝ) :
    HasDerivAt (wave b p c)
      (wave b (X ^ 2 * (p - derivative p)) c x +
        wave b (X ^ 2 * p * C b) (c - Real.pi / 2) x) x := by
  by_cases hx : x = 0
  · subst x
    simp only [wave, expNegInvGlue.zero, mul_zero, zero_mul, add_zero]
    rw [hasDerivAt_iff_tendsto_slope]
    have ht := (expNegInvGlue.tendsto_polynomial_inv_mul_zero (p * X)).norm
    simp only [norm_zero] at ht
    apply squeeze_zero_norm _ (ht.mono_left inf_le_left)
    intro x
    simp only [slope_def_field, wave, expNegInvGlue.zero, mul_zero, zero_mul, sub_zero,
      eval_mul, eval_X, div_eq_mul_inv]
    rw [show p.eval x⁻¹ * expNegInvGlue x * Real.cos (b * x⁻¹ + c) * x⁻¹ =
      (p.eval x⁻¹ * x⁻¹ * expNegInvGlue x) * Real.cos (b * x⁻¹ + c) by ring]
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  · have hp := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p x
    have hphase := ((hasDerivAt_inv hx).const_mul b).add_const c
    convert hp.mul hphase.cos using 1 <;> try rfl
    simp only [wave, eval_mul, eval_pow, eval_X, eval_sub, eval_C,
      show b * x⁻¹ + (c - Real.pi / 2) = (b * x⁻¹ + c) - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two]
    ring

private lemma wave_smooth (b : ℝ) (p : ℝ[X]) (c : ℝ) : ContDiff ℝ ∞ (wave b p c) := by
  apply contDiff_all_iff_nat.2 (fun m => ?_) ⊤
  induction m generalizing p c with
  | zero =>
    exact contDiff_zero.2 (Differentiable.continuous fun x =>
      (wave_derivative b p c x).differentiableAt)
  | succ m ih =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨fun x => (wave_derivative b p c x).differentiableAt,
      by simp, ?_⟩
    have hd : deriv (wave b p c) = fun x =>
        wave b (X ^ 2 * (p - derivative p)) c x +
          wave b (X ^ 2 * p * C b) (c - Real.pi / 2) x :=
      funext fun x => (wave_derivative b p c x).deriv
    rw [hd]
    exact (ih _ _).add (ih _ _)

noncomputable def witness (x : ℝ) : ℝ := wave (32 * Real.pi) 1 0 (32 * x)

lemma witness_smooth : ContDiff ℝ ∞ witness :=
  (wave_smooth _ _ _).comp (contDiff_const.mul contDiff_id)

lemma witness_sample (n : ℕ) (hn : 0 < n) :
    witness (1 / (n : ℝ)) = Real.exp (-(n : ℝ) / 32) * (-1) ^ n := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < 32 * (1 / (n : ℝ)) := by positivity
  have hi : (32 * (1 / (n : ℝ)))⁻¹ = n / 32 := by
    field_simp
  simp only [witness, wave, Polynomial.eval_one, one_mul, add_zero, expNegInvGlue,
    if_neg hpos.not_ge, hi]
  rw [show 32 * Real.pi * ((n : ℝ) / 32) = n * Real.pi by ring, Real.cos_nat_mul_pi]
  ring_nf

noncomputable def difference (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (f z - f (z + 1)) / 2

private lemma difference_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (difference f) := by
  unfold difference
  fun_prop

private lemma difference_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) (B : ℝ)
    (hb : ∀ w : ℂ, dist w z ≤ 2 → ‖f w‖ ≤ B) : ‖difference f z‖ ≤ B / 2 := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => f (z + t)) (deriv f (z + x)) x := by
    have h := (hf (z + x)).hasDerivAt.comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).const_add z)
    simpa using h.comp_ofReal
  have hstep := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ => f (z + t)) (C := B) (fun x _ => (hd x).hasDerivWithinAt)
    (by
      intro x hx
      have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        (c := z + x) (R := 1) (C := B) (by norm_num) hf.diffContOnCl (by
          intro w hw
          apply hb
          have hdist : dist (z + (x : ℂ)) z = x := by
            simp [dist_eq_norm, abs_of_nonneg hx.1]
          calc
            dist w z ≤ dist w (z + x) + dist (z + x) z := dist_triangle _ _ _
            _ ≤ 2 := by rw [Metric.mem_sphere.mp hw, hdist]; linarith [hx.2])
      simpa using h)
  simp only [Complex.ofReal_one, Complex.ofReal_zero, add_zero] at hstep
  simp only [difference, norm_div, Complex.norm_ofNat]
  rw [norm_sub_rev]
  exact div_le_div_of_nonneg_right hstep (by norm_num)

noncomputable def differences : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, f => f
  | n + 1, f => differences n (difference f)

lemma differences_bound (n : ℕ) (f : ℂ → ℂ) (hf : Differentiable ℂ f) (z : ℂ) (B : ℝ)
    (hb : ∀ w : ℂ, dist w z ≤ 2 * (n : ℝ) → ‖f w‖ ≤ B) :
    ‖differences n f z‖ ≤ B / 2 ^ n := by
  induction n generalizing f B with
  | zero => simpa [differences] using hb z (by simp)
  | succ n ih =>
    have hlocal (w : ℂ) (hw : dist w z ≤ 2 * (n : ℝ)) : ‖difference f w‖ ≤ B / 2 := by
      apply difference_bound hf
      intro v hv
      apply hb
      push_cast
      linarith [dist_triangle v w z]
    calc
      ‖differences (n + 1) f z‖ ≤ (B / 2) / 2 ^ n :=
        ih _ (difference_differentiable hf) _ hlocal
      _ = B / 2 ^ (n + 1) := by rw [pow_succ]; ring

lemma differences_alternating (n N : ℕ) (f : ℂ → ℂ)
    (hs : ∀ j : ℕ, N ≤ j → ‖f j - (-1 : ℂ) ^ j‖ ≤ 1 / 2) :
    ∀ j : ℕ, N ≤ j → ‖differences n f j - (-1 : ℂ) ^ j‖ ≤ 1 / 2 := by
  induction n generalizing f with
  | zero => exact hs
  | succ n ih =>
    apply ih (difference f)
    intro j hj
    have h₁ := hs j hj
    have h₂ := hs (j + 1) (by omega)
    have he : difference f j - (-1 : ℂ) ^ j =
        ((f j - (-1 : ℂ) ^ j) - (f (j + 1 : ℕ) - (-1 : ℂ) ^ (j + 1))) / 2 := by
      simp only [difference, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    rw [he, norm_div, Complex.norm_ofNat]
    have ht := norm_sub_le (f j - (-1 : ℂ) ^ j) (f (j + 1 : ℕ) - (-1 : ℂ) ^ (j + 1))
    linarith

noncomputable def weighted (g : ℂ → ℂ) (z : ℂ) : ℂ := Complex.exp (z / 32) * g z

private lemma sample_estimate (g : ℂ → ℂ) (C : ℝ)
    (h : ∀ t : ℝ, 1 ≤ t → ‖(witness (1 / t) : ℂ) - g t‖ ≤ C * Real.exp (-t))
    (n : ℕ) (hn : 0 < n) :
    ‖weighted g n - (-1 : ℂ) ^ n‖ ≤ |C| * Real.exp (-(31 / 32 : ℝ)) ^ n := by
  have raw := h (n : ℝ) (by exact_mod_cast hn)
  rw [witness_sample n hn] at raw
  have hc : ((Real.exp (-(n : ℝ) / 32) * (-1) ^ n : ℝ) : ℂ) =
      Complex.exp (-((n : ℂ) / 32)) * (-1) ^ n := by
    push_cast
    rw [neg_div]
  rw [hc, norm_sub_rev] at raw
  have he : weighted g n - (-1 : ℂ) ^ n =
      Complex.exp ((n : ℂ) / 32) * (g n - Complex.exp (-((n : ℂ) / 32)) * (-1) ^ n) := by
    rw [weighted, mul_sub, ← mul_assoc, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero, one_mul]
  rw [he, norm_mul, Complex.norm_exp]
  have hre : ((n : ℂ) / 32).re = (n : ℝ) / 32 := by simp
  rw [hre]
  calc
    _ ≤ Real.exp ((n : ℝ) / 32) * (|C| * Real.exp (-n)) := by
      gcongr
      exact raw.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    _ = |C| * Real.exp (-(31 / 32 : ℝ)) ^ n := by
      rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
      congr 2
      ring

private lemma disk_estimate (g : ℂ → ℂ) (M : ℝ)
    (h : ∀ z : ℂ, -(32 : ℝ) ≤ z.re → ‖g z‖ * Real.exp (-(‖z‖ / 32)) ≤ M)
    (n : ℕ) (w : ℂ) (hw : dist w (↑(2 * n : ℕ) : ℂ) ≤ 2 * (n : ℝ)) :
    ‖weighted g w‖ ≤ |M| * Real.exp ((n : ℝ) / 4) := by
  let z : ℂ := (2 * n : ℕ)
  change dist w z ≤ _ at hw
  have hr : z.re = 2 * (n : ℝ) := by simp [z]
  have hnorm : ‖z‖ = 2 * (n : ℝ) := by simp [z]
  have hwre : 0 ≤ w.re := by
    have H := Complex.re_le_norm (z - w)
    rw [Complex.sub_re, hr, ← dist_eq_norm, dist_comm] at H
    linarith
  have hwn : ‖w‖ ≤ 4 * (n : ℝ) := by
    have H := dist_triangle w z 0
    rw [dist_zero_right, dist_zero_right, hnorm] at H
    linarith
  have H := h w (by linarith)
  rw [Real.exp_neg, ← div_eq_mul_inv] at H
  have bound := (div_le_iff₀ (Real.exp_pos _)).mp (H.trans (le_abs_self M))
  rw [weighted, norm_mul, Complex.norm_exp]
  have hre : (w / 32).re = w.re / 32 := by simp
  rw [hre]
  calc
    _ ≤ Real.exp (‖w‖ / 32) * (|M| * Real.exp (‖w‖ / 32)) := by
      gcongr
      exact Complex.re_le_norm w
    _ = |M| * Real.exp (‖w‖ / 32 + ‖w‖ / 32) := by rw [Real.exp_add]; ring
    _ ≤ _ := by gcongr; linarith

private lemma alternating_impossible (g : ℂ → ℂ) (hg : Differentiable ℂ g) (M : ℝ)
    (hM : ∀ z : ℂ, -(32 : ℝ) ≤ z.re → ‖g z‖ * Real.exp (-(‖z‖ / 32)) ≤ M)
    (N : ℕ) (hs : ∀ j : ℕ, N ≤ j → ‖weighted g j - (-1 : ℂ) ^ j‖ ≤ 1 / 2) : False := by
  have hratio : Real.exp (1 / 4 : ℝ) / 2 < 1 := by
    have h := Real.exp_lt_two_add_div_two_sub (x := 1 / 4) (by norm_num) (by norm_num)
    norm_num at h
    linarith
  have decay : Tendsto (fun m : ℕ => |M| * (Real.exp (1 / 4 : ℝ) / 2) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := |M|)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio)
  obtain ⟨m, hm, hsmall⟩ := ((eventually_ge_atTop N).and
    (decay.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  have hd : Differentiable ℂ (weighted g) := by unfold weighted; fun_prop
  have hupper := differences_bound m (weighted g) hd (↑(2 * m : ℕ) : ℂ) _
    (disk_estimate g M hM m)
  have he : |M| * Real.exp ((m : ℝ) / 4) / 2 ^ m = |M| * (Real.exp (1 / 4) / 2) ^ m := by
    rw [div_pow, ← Real.exp_nat_mul]
    ring_nf
  rw [he] at hupper
  have hlower := differences_alternating m N (weighted g) hs (2 * m) (by omega)
  have htri := norm_sub_norm_le ((-1 : ℂ) ^ (2 * m)) (differences m (weighted g) (2 * m : ℕ))
  rw [norm_sub_rev] at htri
  simp only [norm_pow, norm_neg, norm_one, one_pow] at htri
  linarith

end OMA.EntireApproximation

open OMA.EntireApproximation

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490808.main) := by
  intro hall
  obtain ⟨g, ⟨hg, hgrowth⟩, C, hc⟩ := hall witness witness_smooth.contDiffOn
  obtain ⟨M, hM⟩ := hgrowth 32 (by decide)
  have decay : Tendsto (fun n : ℕ => |C| * Real.exp (-(31 / 32 : ℝ)) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := |C|)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num : -(31 / 32 : ℝ) < 0)))
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (decay.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  apply alternating_impossible g hg M hM (max N 1)
  intro n hn
  exact (sample_estimate g C hc n (by omega)).trans (hN n (by omega)).le
