import OMAStatements.S_mo_86664
import Mathlib

/-
Disproof of the statement for MathOverflow question 86664 (decay of oscillatory integrals),
following the answer of Michael Greenblatt: take the linear phase `ψ(x,t) = x t`, so that
`Ψ(x) = ∫ e^{ixt} a(t) dt` is an inverse Fourier transform, and choose `a` as the Fourier
transform of a Schwartz function `G` that decays faster than every power but slower than every
stretched exponential.

Step 1. `phi` is a smooth bump (from `ContDiffBump`) equal to `1` at `0` and vanishing when
`|y| ≥ 1/3`.
Step 2. With weights `w n = exp (-(log (1 + |n|))^2)` for `n : ℤ`, put
`g0 x = w (round x) * phi (x - round x)`. Near every point `x0`, `g0` agrees with the single
smooth function `x ↦ w n0 * phi (x - n0)`, `n0 = round x0` (all other bumps vanish within
distance `1/6` of `x0`). Hence `g0` is smooth and its iterated derivatives at `x0` are
`w n0` times those of `phi` at `x0 - n0`.
Step 3. Since `(1 + |n|)^k w n = exp (k L - L^2) ≤ exp (k^2/4)` with `L = log (1 + |n|)`,
and the derivatives of `phi` are bounded, `|x|^k ‖D^m g0 x‖` is bounded: `g0` is a Schwartz
function `G`, with `G n = w n` for natural `n`.
Step 4. Let `a = 𝓕 G`. By Fourier inversion for Schwartz functions, for `ψ(x,t) = x t` we get
`Ψ(x) = (𝓕⁻ (𝓕 G)) (x / (2π)) = G (x / (2π))`.
Step 5. The hypotheses hold: `ψ` is smooth, `∂ψ/∂t = x ≥ 1 · x^1` for `x ≥ 0`, and `Ψ` is
rapidly decreasing because `G` is Schwartz.
Step 6. If `Ψ(x) = O(exp (-c x^C))`, evaluate at `u = 2π n`: `Ψ(u) = w n ≥ exp (-(log u)^2)`,
so `exp (c u^C - (log u)^2)` stays bounded, while `(log u)^2 = o(u^C)` forces
`c u^C - (log u)^2 → ∞`. Contradiction.
-/

open SchwartzMap Filter Asymptotics

namespace OMA.P86664

/-- The bump: equal to one near zero, vanishing outside the ball of radius one third. -/
noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1/6, 1/3, by norm_num, by norm_num⟩

noncomputable def phi (y : ℝ) : ℂ := ((bump y : ℝ) : ℂ)

lemma phi_contDiff : ContDiff ℝ (⊤ : ℕ∞) phi :=
  Complex.ofRealCLM.contDiff.comp bump.contDiff

lemma phi_zero_of_le {y : ℝ} (hy : 1/3 ≤ |y|) : phi y = 0 := by
  unfold phi
  rw [bump.zero_of_le_dist]
  · simp
  · simpa [bump, Real.dist_eq] using hy

lemma phi_zero : phi 0 = 1 := by
  unfold phi
  rw [bump.one_of_mem_closedBall]
  · simp
  · simp [bump]

lemma phi_hasCompactSupport : HasCompactSupport phi := by
  have : HasCompactSupport (fun y : ℝ => (bump y : ℝ)) := bump.hasCompactSupport
  exact this.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)

/-- Weights. -/
noncomputable def w (n : ℤ) : ℝ := Real.exp (-(Real.log (1 + |(n : ℝ)|)) ^ 2)

noncomputable def h (n : ℤ) (x : ℝ) : ℂ := (w n : ℂ) * phi (x - n)

noncomputable def g0 (x : ℝ) : ℂ := h (round x) x

lemma h_contDiff (n : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (h n) := by
  unfold h
  exact contDiff_const.mul (phi_contDiff.comp (contDiff_id.sub contDiff_const))

lemma g0_eventuallyEq (x0 : ℝ) : g0 =ᶠ[nhds x0] h (round x0) := by
  have hb : Metric.ball x0 (1/6) ∈ nhds x0 := Metric.ball_mem_nhds _ (by norm_num)
  filter_upwards [hb] with x hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  unfold g0
  by_cases hr : round x = round x0
  · rw [hr]
  · -- both sides vanish
    have h1 : |x - round x| ≤ 1/2 := abs_sub_round x
    have h2 : |x0 - round x0| ≤ |x0 - round x| := round_le x0 (round x)
    have h3 : |x - round x| ≤ |x - round x0| := round_le x (round x0)
    have hne : (1 : ℝ) ≤ |((round x : ℤ) : ℝ) - ((round x0 : ℤ) : ℝ)| := by
      have : round x - round x0 ≠ 0 := sub_ne_zero.mpr hr
      have h' : (1 : ℤ) ≤ |round x - round x0| := Int.one_le_abs this
      exact_mod_cast h'
    have e1 : 1/3 ≤ |x - round x| := by
      have := abs_sub_le ((round x : ℤ) : ℝ) x0 ((round x0 : ℤ) : ℝ)
      have := abs_sub_comm ((round x : ℤ) : ℝ) x0
      have := abs_sub_le x0 x ((round x : ℤ) : ℝ)
      have := abs_sub_comm x0 x
      have := abs_sub_comm (x0) ((round x0 : ℤ) : ℝ)
      linarith
    have e2 : 1/3 ≤ |x - round x0| := le_trans e1 h3
    unfold h
    rw [phi_zero_of_le e1, phi_zero_of_le e2]
    simp

lemma g0_contDiff : ContDiff ℝ (⊤ : ℕ∞) g0 := by
  rw [contDiff_iff_contDiffAt]
  intro x0
  exact ((h_contDiff (round x0)).contDiffAt).congr_of_eventuallyEq (g0_eventuallyEq x0)

lemma iteratedFDeriv_g0 (k : ℕ) (x0 : ℝ) :
    iteratedFDeriv ℝ k g0 x0 = (w (round x0) : ℂ) • iteratedFDeriv ℝ k phi (x0 - round x0) := by
  rw [((g0_eventuallyEq x0).iteratedFDeriv ℝ k).eq_of_nhds]
  have : h (round x0) = (w (round x0) : ℂ) • (fun x => phi (x - round x0)) := by
    funext x; simp [h]
  rw [this, iteratedFDeriv_const_smul_apply, iteratedFDeriv_comp_sub]
  exact ((phi_contDiff.comp (contDiff_id.sub contDiff_const)).of_le (by exact_mod_cast le_top)).contDiffAt

lemma w_bound (k : ℕ) (n : ℤ) : (1 + |(n : ℝ)|) ^ k * w n ≤ Real.exp ((k : ℝ) ^ 2 / 4) := by
  set L := Real.log (1 + |(n : ℝ)|)
  have hpos : 0 < 1 + |(n : ℝ)| := by positivity
  have : (1 + |(n : ℝ)|) ^ k = Real.exp (k * L) := by
    rw [Real.exp_nat_mul, Real.exp_log hpos]
  rw [this, w, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (L - k / 2)]

lemma g0_decay (k n : ℕ) : ∃ C, ∀ x : ℝ, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n g0 x‖ ≤ C := by
  obtain ⟨M, hM⟩ := (phi_contDiff.continuous_iteratedFDeriv (m := n)
    (by exact_mod_cast le_top)).bounded_above_of_compact_support
    (phi_hasCompactSupport.iteratedFDeriv n)
  refine ⟨Real.exp ((k : ℝ) ^ 2 / 4) * max M 0, fun x => ?_⟩
  rw [iteratedFDeriv_g0, norm_smul]
  have hx : ‖x‖ ≤ 1 + |((round x : ℤ) : ℝ)| := by
    have := abs_sub_round x
    rw [Real.norm_eq_abs]
    have := abs_sub_abs_le_abs_sub x ((round x : ℤ) : ℝ)
    linarith
  have hw : 0 ≤ w (round x) := (Real.exp_pos _).le
  have h1 : ‖x‖ ^ k ≤ (1 + |((round x : ℤ) : ℝ)|) ^ k :=
    pow_le_pow_left₀ (norm_nonneg _) hx k
  have h2 : ‖iteratedFDeriv ℝ n phi (x - round x)‖ ≤ max M 0 := le_trans (hM _) (le_max_left _ _)
  have h3 := w_bound k (round x)
  have hn : ‖(w (round x) : ℂ)‖ = w (round x) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  rw [hn]
  calc ‖x‖ ^ k * (w (round x) * ‖iteratedFDeriv ℝ n phi (x - round x)‖)
      ≤ (1 + |((round x : ℤ) : ℝ)|) ^ k * (w (round x) * max M 0) := by
        apply mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hw) (by positivity) (by positivity)
    _ = ((1 + |((round x : ℤ) : ℝ)|) ^ k * w (round x)) * max M 0 := by ring
    _ ≤ Real.exp ((k : ℝ) ^ 2 / 4) * max M 0 :=
        mul_le_mul_of_nonneg_right h3 (le_max_right _ _)

noncomputable def G : 𝓢(ℝ, ℂ) := ⟨g0, g0_contDiff, g0_decay⟩

lemma G_apply (x : ℝ) : G x = g0 x := rfl

lemma G_nat (n : ℕ) : G n = (w n : ℂ) := by
  rw [G_apply, g0, h]
  have : round ((n : ℝ)) = (n : ℤ) := by
    have := round_intCast (α := ℝ) (n : ℤ)
    simp
  rw [this]
  simp [phi_zero]


noncomputable def A : 𝓢(ℝ, ℂ) := FourierTransform.fourier G

lemma Psi_eq (x : ℝ) : OMA.S_mo_86664.Psi (fun x t => x * t) A x = G (x / (2 * Real.pi)) := by
  have h1 : FourierTransformInv.fourierInv A = G := by
    simp [A]
  have h2 : (FourierTransformInv.fourierInv A) (x / (2 * Real.pi)) = G (x / (2 * Real.pi)) := by
    rw [h1]
  rw [← h2, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  unfold OMA.S_mo_86664.Psi
  congr 1
  funext t
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  congr 1
  congr 1
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  field_simp


lemma key {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    Tendsto (fun u : ℝ => c * u ^ C - (Real.log u) ^ 2) atTop atTop := by
  have h1 : (fun u : ℝ => (Real.log u) ^ 2) =o[atTop] fun u => (u ^ (C / 2)) ^ 2 :=
    (isLittleO_log_rpow_atTop (by linarith : 0 < C / 2)).pow (by norm_num)
  have h2 : ∀ᶠ u : ℝ in atTop, (Real.log u) ^ 2 ≤ c / 2 * u ^ C := by
    filter_upwards [h1.def (by linarith : 0 < c / 2), eventually_ge_atTop 0] with u hu hu0
    have e : (u ^ (C / 2)) ^ 2 = u ^ C := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0]
      norm_num
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg hu0 _)] at hu
    exact hu
  have h3 : Tendsto (fun u : ℝ => c / 2 * u ^ C) atTop atTop :=
    (tendsto_rpow_atTop hC).const_mul_atTop (by linarith)
  refine tendsto_atTop_mono' atTop ?_ h3
  filter_upwards [h2] with u hu
  linarith

end OMA.P86664

open OMA.P86664 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86664.main) := by
  intro H
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1 * p.2) :=
    contDiff_fst.mul contDiff_snd
  have hder : ∃ α : ℝ, 0 < α ∧ ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, ∀ t : ℝ,
      K * x ^ α ≤ |deriv ((fun x t : ℝ => x * t) x) t| := by
    refine ⟨1, one_pos, 1, one_pos, ?_⟩
    filter_upwards [eventually_ge_atTop 0] with x hx t
    have : deriv (fun t : ℝ => x * t) t = x := by
      simp
    simp only [this, Real.rpow_one, one_mul]
    exact le_abs_self x
  have hdecay : ∀ N : ℕ, OMA.S_mo_86664.Psi (fun x t => x * t) A =O[atTop] fun x : ℝ => x ^ (-(N : ℝ)) := by
    intro N
    refine Asymptotics.IsBigO.of_bound
      ((2 * Real.pi) ^ N * SchwartzMap.seminorm ℂ N 0 G) ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Psi_eq]
    have hb := SchwartzMap.norm_pow_mul_le_seminorm ℂ G N (x / (2 * Real.pi))
    have hpi : 0 < 2 * Real.pi := by positivity
    have hy : 0 < x / (2 * Real.pi) := div_pos hx hpi
    have e1 : ‖x ^ (-(N : ℝ))‖ = (x ^ N)⁻¹ := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx _), Real.rpow_neg hx.le,
        Real.rpow_natCast]
    rw [e1]
    rw [Real.norm_eq_abs, abs_of_pos hy, div_pow] at hb
    have hxN : 0 < x ^ N := pow_pos hx N
    have hpN : 0 < (2 * Real.pi) ^ N := pow_pos hpi N
    rw [div_mul_eq_mul_div, div_le_iff₀ hpN] at hb
    rw [← div_eq_mul_inv, le_div_iff₀ hxN]
    linarith
  obtain ⟨c, hc, C, hC, hO⟩ := H A (fun x t => x * t) hsmooth hder hdecay
  obtain ⟨K, hK⟩ := hO.bound
  have ht : Tendsto (fun n : ℕ => 2 * Real.pi * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have hev := ht.eventually hK
  have hbig := (Real.tendsto_exp_atTop.comp ((key hc hC).comp ht)).eventually
    (eventually_gt_atTop K)
  obtain ⟨n, hn1, hn2, hn3⟩ := (hev.and (hbig.and (eventually_ge_atTop 1))).exists
  simp only [Function.comp] at hn1 hn2
  set u := 2 * Real.pi * (n : ℝ) with hu
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn3
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hupos : 0 < u := by positivity
  have hPsi : OMA.S_mo_86664.Psi (fun x t => x * t) A u = (w n : ℂ) := by
    rw [Psi_eq]
    have : u / (2 * Real.pi) = (n : ℝ) := by
      rw [hu]; field_simp
    rw [this, G_nat]
  rw [hPsi, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hn1
  have hwabs : w n ≤ ‖w n‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
  -- w n ≥ exp (-(log u)^2)
  have hlog : Real.log (1 + |((n : ℤ) : ℝ)|) ≤ Real.log u := by
    apply Real.log_le_log (by positivity)
    have : |((n : ℤ) : ℝ)| = n := by simp
    rw [this, hu]
    nlinarith
  have hlog0 : 0 ≤ Real.log (1 + |((n : ℤ) : ℝ)|) := Real.log_nonneg (by
    have := abs_nonneg ((n : ℤ) : ℝ); linarith)
  have hw : Real.exp (-(Real.log u) ^ 2) ≤ w n := by
    unfold w
    apply Real.exp_le_exp.mpr
    have : Real.log (1 + |((n : ℤ) : ℝ)|) ^ 2 ≤ Real.log u ^ 2 := by
      exact pow_le_pow_left₀ hlog0 hlog 2
    have e : ((n : ℤ) : ℝ) = (n : ℝ) := by simp
    simp only [e] at this ⊢
    linarith
  have hfin : Real.exp (c * u ^ C - Real.log u ^ 2) ≤ K := by
    have e : Real.exp (c * u ^ C - Real.log u ^ 2) =
        Real.exp (-(Real.log u) ^ 2) / Real.exp (-c * u ^ C) := by
      rw [← Real.exp_sub]; ring_nf
    rw [e, div_le_iff₀ (Real.exp_pos _)]
    linarith
  linarith

