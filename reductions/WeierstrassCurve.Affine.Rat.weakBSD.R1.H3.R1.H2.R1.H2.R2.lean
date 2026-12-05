import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2
-- Credit: @tugayabdulla
--
-- The Mellin route to the functional equation of the additive twists. For a rational cusp r put
-- F_r(y) = sum_n a_n e(n (r + i y)). On Re s > 3/2 the Mellin transform of F_r is the completed
-- twisted L-series (2 pi)^(-s) Gamma(s) L(E, r, s), by termwise Gamma integrals. For
-- gamma = (A B; C D) in Gamma0(N) the weight-two transformation law, evaluated on the vertical line
-- tau = -D/C + i t (where C tau + D = i C t and gamma tau = A/C + i/(C^2 t)), reads
--   F_(A/C)(1/(C^2 t)) = -C^2 t^2 F_(-D/C)(t),
-- and the substitution u = 1/(C^2 t) in the Mellin integral turns it into
--   L_1(s) = -(C^2)^(1-s) L_2(2-s).
-- The same law for gamma^(-1) gives rapid decay of both q-series at 0 from their exponential
-- decay at infinity, so both Mellin transforms are entire, and they agree with the given entire
-- L_1, L_2 by the identity theorem. Proved here: all of the analysis.
-- H1: absolute convergence of the L-series on Re s > 3/2.
-- H2: the weight-two transformation law for Gamma0(N), restricted to these vertical lines
--     (the modularity input: the q-series of E is a weight-two cusp form of level N).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2

open Complex MeasureTheory Filter Asymptotics Set Topology

/-- Absolute convergence of the L-series on the half-plane `Re s > 3/2`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∀ s : ℂ, 3 / 2 < s.re →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

/-- The weight-two transformation law for `Γ₀(N)` on the vertical line through the cusp `-D/C`:
with `τ = -D/C + i t` one has `Cτ + D = i C t` and `γ τ = A/C + i/(C² t)`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ N : ℕ, 0 < N ∧ ∀ A B C D : ℤ, A * D - B * C = 1 → (N : ℤ) ∣ C → C ≠ 0 →
      ∀ t : ℝ, 0 < t →
        (∑' n : ℕ, (E.LFunction n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n *
          ((((A : ℝ) / (C : ℝ) : ℝ) : ℂ) + Complex.I * ((1 / ((C : ℝ) ^ 2 * t) : ℝ) : ℂ)))) =
          -((((C : ℝ) ^ 2 * t ^ 2 : ℝ)) : ℂ) * ∑' n : ℕ, (E.LFunction n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * n * (((-(D : ℝ) / (C : ℝ) : ℝ) : ℂ) +
              Complex.I * (t : ℂ)))


private lemma bot_aux (f : ℝ → ℂ)
    (hbot : ∀ N : ℕ, f =O[𝓝[>] 0] fun t : ℝ => t ^ (N : ℝ)) (N : ℕ) :
    f =O[𝓝[>] 0] (· ^ (-(-(N : ℝ)))) := by
  simpa only [neg_neg] using hbot N

private lemma conv_aux (f : ℝ → ℂ) (hc : ContinuousOn f (Ioi 0))
    (htop : f =O[atTop] fun t : ℝ => Real.exp (-Real.pi * t))
    (hbot : ∀ N : ℕ, f =O[𝓝[>] 0] fun t : ℝ => t ^ (N : ℝ)) (s : ℂ) (hs : -1 < s.re) :
    IntegrableOn (fun t : ℝ => t ^ (s.re - 1) * ‖f t‖) (Ioi 0) := by
  have hli : LocallyIntegrableOn f (Ioi 0) := hc.locallyIntegrableOn measurableSet_Ioi
  have h := mellinConvergent_of_isBigO_rpow_exp Real.pi_pos hli htop (bot_aux f hbot 1)
    (s := s) (by simpa using hs)
  rw [MellinConvergent,
    mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hli.aestronglyMeasurable] at h
  exact h

lemma mellin_entire_bounded (f : ℝ → ℂ) (hc : ContinuousOn f (Ioi 0))
    (htop : f =O[atTop] fun t : ℝ => Real.exp (-Real.pi * t))
    (hbot : ∀ N : ℕ, f =O[𝓝[>] 0] fun t : ℝ => t ^ (N : ℝ)) :
    Differentiable ℂ (mellin f) ∧
      ∃ M : ℝ, ∀ s : ℂ, s.re ∈ Icc (0 : ℝ) 2 → ‖mellin f s‖ ≤ M := by
  have hli : LocallyIntegrableOn f (Ioi 0) := hc.locallyIntegrableOn measurableSet_Ioi
  refine ⟨fun s => ?_, ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (-s.re)
    exact mellin_differentiableAt_of_isBigO_rpow_exp Real.pi_pos hli htop (bot_aux f hbot N)
      (by linarith)
  · have h0 := conv_aux f hc htop hbot 0 (by simp)
    have h2 := conv_aux f hc htop hbot 2 (by norm_num)
    simp only [zero_re, zero_sub, re_ofNat] at h0 h2
    refine ⟨∫ t in Ioi 0, (t ^ (-1 : ℝ) * ‖f t‖ + t ^ ((2 : ℝ) - 1) * ‖f t‖), ?_⟩
    intro s hs
    rw [mellin]
    refine norm_integral_le_of_norm_le (h0.add h2) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    have ht' : (0 : ℝ) < t := ht
    rw [norm_smul, norm_cpow_eq_rpow_re_of_pos ht', sub_re, one_re, ← add_mul]
    gcongr
    have e1 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [e1]
    rcases le_total t 1 with h | h
    · exact le_add_of_le_of_nonneg
        (Real.rpow_le_rpow_of_exponent_ge ht' h (by linarith [hs.1])) (Real.rpow_nonneg ht'.le _)
    · exact le_add_of_nonneg_of_le (Real.rpow_nonneg ht'.le _)
        (Real.rpow_le_rpow_of_exponent_le h (by linarith [hs.2]))

private lemma norm_exp_two_pi_I_D (n : ℕ) (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

private lemma coeff_bound_D (a : ℕ → ℂ) (ha0 : a 0 = 0) (h2 : LSeriesSummable a 2) (n : ℕ) :
    ‖a n‖ ≤ (∑' k, ‖LSeries.term a 2 k‖) * (n : ℝ) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ha0]
  have hle : ‖LSeries.term a 2 n‖ ≤ ∑' k, ‖LSeries.term a 2 k‖ :=
    h2.norm.le_tsum n (fun _ _ => norm_nonneg _)
  have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have heq : ‖LSeries.term a 2 n‖ = ‖a n‖ / (n : ℝ) ^ 2 := by
    rw [LSeries.norm_term_eq, if_neg hn]
    norm_num
  rw [heq, div_le_iff₀ hpos] at hle
  exact hle

lemma mellin_qser_eq (a : ℕ → ℂ) (r : ℝ) (ha0 : a 0 = 0)
    (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable a s) (s : ℂ) (hs : 3 / 2 < s.re) :
    mellin (fun y : ℝ => ∑' n : ℕ, a n *
      Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℂ) + Complex.I * y))) s =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
        LSeries (fun n : ℕ => a n * Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))) s := by
  set b : ℕ → ℂ := fun n => a n * Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))
    with hb
  have hb0 : b 0 = 0 := by simp [hb, ha0]
  have hnb : ∀ n, ‖b n‖ = ‖a n‖ := fun n => by
    rw [hb]; dsimp only; rw [norm_mul, norm_exp_two_pi_I_D, mul_one]
  have hs0 : 0 < s.re := by linarith
  set p : ℕ → ℝ := fun n => 2 * Real.pi * n with hp
  have hpp : ∀ n, b n = 0 ∨ 0 < p n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · exact Or.inl hb0
    · right; simp only [hp]; have : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      positivity
  have h2 : LSeriesSummable a 2 := hsum 2 (by norm_num)
  set C := ∑' k, ‖LSeries.term a 2 k‖
  have hterm : ∀ (t : ℝ) (n : ℕ), a n *
      Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℂ) + Complex.I * t)) =
      b n * ((Real.exp (-p n * t) : ℝ) : ℂ) := by
    intro t n
    rw [hb, hp]; dsimp only
    rw [Complex.ofReal_exp, mul_assoc (a n), ← Complex.exp_add]
    congr 2
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hF : ∀ t ∈ Ioi (0:ℝ), HasSum (fun n => b n * ((Real.exp (-p n * t) : ℝ) : ℂ))
      (∑' n : ℕ, a n *
        Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℂ) + Complex.I * t))) := by
    intro t ht
    simp_rw [hterm t]
    apply Summable.hasSum
    have ht' : 0 < 2 * Real.pi * t := by
      have := Real.pi_pos; have : (0:ℝ) < t := ht; positivity
    refine Summable.of_norm_bounded
      ((Real.summable_pow_mul_exp_neg_nat_mul 2 ht').mul_left C) (fun n => ?_)
    rw [norm_mul, hnb, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    have : Real.exp (-p n * t) = Real.exp (-(2 * Real.pi * t) * n) := by
      rw [hp]; congr 1; ring
    rw [this, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (coeff_bound_D a ha0 h2 n) (Real.exp_pos _).le
  have h_sum : Summable fun n => ‖b n‖ / (p n) ^ s.re := by
    have hL := (hsum s hs).norm
    have := hL.mul_left (((2 * Real.pi) ^ s.re)⁻¹)
    refine this.congr (fun n => ?_)
    rw [LSeries.norm_term_eq, hnb]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ha0]
    rw [if_neg hn, hp]; dsimp only
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
    field_simp
  have H := hasSum_mellin hpp hs0 hF h_sum
  rw [← H.tsum_eq, LSeries, ← tsum_mul_left]
  congr 1
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hb0]
  rw [LSeries.term_of_ne_zero hn, hp]
  dsimp only
  have hpi : (0:ℝ) ≤ 2 * Real.pi := by positivity
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpi (Nat.cast_nonneg _),
    Complex.cpow_neg]
  push_cast
  have h1 : ((2:ℂ) * Real.pi) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp [Real.pi_ne_zero]
  have h2 : (n : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp [hn]
  field_simp


lemma coeff_bound (a : ℕ → ℂ) (h : LSeriesSummable a 2) (ha0 : a 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ 2 := by
  obtain ⟨B, hB⟩ := (h.tendsto_cofinite_zero.norm).bddAbove_range_of_cofinite
  refine ⟨max B 0, le_max_right _ _, fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ha0]
  have h1 : ‖LSeries.term a 2 n‖ ≤ B := hB ⟨n, rfl⟩
  rw [LSeries.norm_term_eq, if_neg hn] at h1
  have hpos : (0 : ℝ) < (n : ℝ) ^ ((2 : ℂ).re) := by
    have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    positivity
  have h2 : (n : ℝ) ^ ((2 : ℂ).re) = (n : ℝ) ^ 2 := by
    norm_num
  rw [div_le_iff₀ hpos, h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

private lemma norm_qterm (a : ℕ → ℂ) (r y : ℝ) (n : ℕ) :
    ‖a n * Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℂ) + Complex.I * y))‖ =
      ‖a n‖ * Real.exp (-(2 * Real.pi * n * y)) := by
  rw [norm_mul, Complex.norm_exp]
  congr 2
  simp [mul_add, Complex.mul_re, Complex.mul_im]

private lemma qterm_bound (a : ℕ → ℂ) (r C δ y : ℝ) (hC : ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ 2)
    (hy : δ ≤ y) (n : ℕ) :
    ‖a n * Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℂ) + Complex.I * y))‖ ≤
      C * ((n : ℝ) ^ 2 * Real.exp (-(2 * Real.pi * δ) * n)) := by
  rw [norm_qterm, ← mul_assoc]
  apply mul_le_mul (hC n) _ (Real.exp_pos _).le ((norm_nonneg _).trans (hC n))
  apply Real.exp_le_exp.mpr
  have : (0 : ℝ) ≤ 2 * Real.pi * n := by positivity
  nlinarith

lemma qser_continuousOn (a : ℕ → ℂ) (r C : ℝ) (hC : ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ 2) :
    ContinuousOn (fun y : ℝ => ∑' n : ℕ, a n *
      Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℂ) + Complex.I * y))) (Ioi 0) := by
  intro y0 hy0
  have hy0' : (0 : ℝ) < y0 := hy0
  have hδ : (0 : ℝ) < 2 * Real.pi * (y0 / 2) := by positivity
  have hcont : ContinuousOn (fun y : ℝ => ∑' n : ℕ, a n *
      Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℂ) + Complex.I * y))) (Ioi (y0 / 2)) := by
    refine continuousOn_tsum (u := fun n : ℕ =>
      C * ((n : ℝ) ^ 2 * Real.exp (-(2 * Real.pi * (y0 / 2)) * n))) (fun n => ?_)
      ((Real.summable_pow_mul_exp_neg_nat_mul 2 hδ).mul_left C) (fun n y hy => ?_)
    · fun_prop
    · exact qterm_bound a r C (y0 / 2) y hC (le_of_lt hy) n
  have hmem : Ioi (y0 / 2) ∈ 𝓝 y0 := Ioi_mem_nhds (by linarith)
  exact (hcont.continuousAt hmem).continuousWithinAt

lemma qser_isBigO_atTop (a : ℕ → ℂ) (r C : ℝ) (ha0 : a 0 = 0)
    (hC : ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ 2) :
    (fun y : ℝ => ∑' n : ℕ, a n *
      Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℂ) + Complex.I * y)))
      =O[atTop] fun t : ℝ => Real.exp (-Real.pi * t) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hs : Summable fun n : ℕ => C * ((n : ℝ) ^ 2 * Real.exp (-Real.pi * n)) :=
    (Real.summable_pow_mul_exp_neg_nat_mul 2 hpi).mul_left C
  set K := ∑' n : ℕ, C * ((n : ℝ) ^ 2 * Real.exp (-Real.pi * n)) with hK
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine tsum_of_norm_bounded (hs.hasSum.mul_right (Real.exp (-Real.pi * y))) (fun n => ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ha0]
  rw [norm_qterm]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  calc ‖a n‖ * Real.exp (-(2 * Real.pi * n * y))
      ≤ (C * (n : ℝ) ^ 2) * Real.exp (-Real.pi * n + -Real.pi * y) := by
        apply mul_le_mul (hC n) _ (Real.exp_pos _).le ((norm_nonneg _).trans (hC n))
        apply Real.exp_le_exp.mpr
        have h1 : (n : ℝ) + y ≤ 2 * n * y := by nlinarith
        nlinarith
    _ = C * ((n : ℝ) ^ 2 * Real.exp (-Real.pi * n)) * Real.exp (-Real.pi * y) := by
        rw [Real.exp_add]; ring


lemma decay_transfer (F g : ℝ → ℂ) (c : ℝ) (hc : 0 < c)
    (h : ∀ t : ℝ, 0 < t → g (1 / (c * t)) = -((c * t ^ 2 : ℝ) : ℂ) * F t)
    (hg : g =O[atTop] fun u : ℝ => Real.exp (-Real.pi * u)) :
    ∀ N : ℕ, F =O[𝓝[>] 0] fun t : ℝ => t ^ (N : ℝ) := by
  intro N
  have hφ : Tendsto (fun t : ℝ => 1 / (c * t)) (𝓝[>] 0) atTop := by
    have := tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.2 hc)
    refine this.congr (fun t => ?_)
    rw [one_div, mul_inv]
  have h1 := hg.comp_tendsto hφ
  have key : (fun u : ℝ => Real.exp (-Real.pi * u) * (c * u ^ 2)) =O[atTop]
      (fun u : ℝ => (1 / (c * u)) ^ N) := by
    have h0 := (isLittleO_exp_neg_mul_rpow_atTop Real.pi_pos (-((N : ℝ) + 2))).isBigO
    have h2 := h0.mul (isBigO_refl (fun u : ℝ => c * u ^ 2) atTop)
    refine h2.trans ?_
    apply IsBigO.of_bound (c ^ (N + 1))
    filter_upwards [eventually_gt_atTop 0] with u hu
    rw [Real.rpow_neg hu.le, show ((N : ℝ) + 2) = ((N + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
      abs_of_pos (by positivity)]
    apply le_of_eq
    rw [div_pow, mul_pow, one_pow, pow_add]
    field_simp
    ring
  have key2 := key.comp_tendsto hφ
  have h3 : (fun t : ℝ => (((c * (1 / (c * t)) ^ 2 : ℝ)) : ℂ)) =O[𝓝[>] 0]
      (fun t : ℝ => c * (1 / (c * t)) ^ 2) :=
    isBigO_of_le _ (fun t => by rw [Complex.norm_real])
  have h4 := (h1.mul h3).trans key2
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  refine IsBigO.congr' (h4.neg_left) ?_ ?_
  · filter_upwards [hpos] with t ht
    simp only [Function.comp_apply]
    rw [h t ht]
    have hct : (c * t ^ 2 : ℝ) ≠ 0 := by positivity
    have : (c * (1 / (c * t)) ^ 2) * (c * t ^ 2) = 1 := by field_simp
    have hC : ((c * (1 / (c * t)) ^ 2 : ℝ) : ℂ) * ((c * t ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, this, Complex.ofReal_one]
    linear_combination (F t) * hC
  · filter_upwards [hpos] with t ht
    simp only [Function.comp_apply]
    rw [Real.rpow_natCast]
    congr 1
    field_simp

lemma mellin_fe (F₁ F₂ : ℝ → ℂ) (c : ℝ) (hc : 0 < c)
    (h : ∀ t : ℝ, 0 < t → F₂ (1 / (c * t)) = -((c * t ^ 2 : ℝ) : ℂ) * F₁ t) (s : ℂ) :
    mellin F₁ s = -((c : ℝ) : ℂ) ^ (1 - s) * mellin F₂ (2 - s) := by
  have hcC : ((c : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have h1 : mellin F₁ s = mellin (fun t => (-((c : ℝ) : ℂ)⁻¹) •
      ((t : ℂ) ^ (-2 : ℂ) • (fun u => F₂ u⁻¹) (c * t))) s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : (0 : ℝ) < t := ht
    have htC : ((t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 ht'.ne'
    have hh := h t ht'
    simp only [smul_eq_mul]
    have e : F₂ (c * t)⁻¹ = -((c * t ^ 2 : ℝ) : ℂ) * F₁ t := by
      rw [← hh, one_div]
    rw [e]
    have hp : (t : ℂ) ^ (-2 : ℂ) = ((t : ℂ) ^ 2)⁻¹ := by
      rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, cpow_neg, cpow_natCast]
    rw [hp]
    push_cast
    field_simp
  rw [h1, mellin_const_smul, mellin_cpow_smul, mellin_comp_mul_left (fun u => F₂ u⁻¹) _ hc, mellin_comp_inv]
  simp only [smul_eq_mul]
  have e2 : -(s + -2) = 2 - s := by ring
  rw [e2]
  have e3 : ((c : ℝ) : ℂ) ^ (1 - s) = ((c : ℝ) : ℂ) ^ (-1 : ℂ) * ((c : ℝ) : ℂ) ^ (2 - s) := by
    rw [← cpow_add _ _ hcC]; ring_nf
  rw [e3, cpow_neg_one]
  ring

lemma entire_eq (L M : ℂ → ℂ) (hL : Differentiable ℂ L) (hM : Differentiable ℂ M)
    (h : ∀ s : ℂ, 3 / 2 < s.re → L s = M s) : L = M := by
  have hLa : AnalyticOnNhd ℂ L univ := fun z _ => hL.analyticAt z
  have hMa : AnalyticOnNhd ℂ M univ := fun z _ => hM.analyticAt z
  have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {s : ℂ | 3 / 2 < s.re} := by
    show (3 : ℝ) / 2 < (2 : ℂ).re
    norm_num
  have hev : L =ᶠ[𝓝 (2 : ℂ)] M := by
    filter_upwards [hopen.mem_nhds h2] with s hs
    exact h s hs
  funext z
  exact hLa.eqOn_of_preconnected_of_eventuallyEq hMa isPreconnected_univ (mem_univ 2) hev
    (mem_univ z)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 E hE
  obtain ⟨N, hN, hT⟩ := h2 E
  refine ⟨N, hN, fun A B C D hdet hdiv hC L₁ L₂ hL₁ hL₂ hE₁ hE₂ s => ?_⟩
  have ha0 : ((E.LFunction 0 : ℤ) : ℂ) = 0 := by simp
  obtain ⟨K, -, hK⟩ := coeff_bound (fun n : ℕ ↦ (E.LFunction n : ℂ)) (h1 E 2 (by norm_num)) ha0
  have hCr : (C : ℝ) ≠ 0 := by exact_mod_cast hC
  have hc : (0 : ℝ) < (C : ℝ) ^ 2 := by positivity
  have hT1 := hT A B C D hdet hdiv hC
  have hT2 := hT D (-B) (-C) A (by linarith [hdet]) (dvd_neg.mpr hdiv) (neg_ne_zero.mpr hC)
  have hr1 : ((D : ℝ) / ((-C : ℤ) : ℝ)) = -(D : ℝ) / (C : ℝ) := by push_cast; ring
  have hr2 : (-((A : ℤ) : ℝ) / ((-C : ℤ) : ℝ)) = (A : ℝ) / (C : ℝ) := by push_cast; ring
  have hsq : ((-C : ℤ) : ℝ) ^ 2 = (C : ℝ) ^ 2 := by push_cast; ring
  rw [hr1, hr2, hsq] at hT2
  have hb1 := decay_transfer _ _ _ hc hT1
    (qser_isBigO_atTop _ ((A : ℝ) / (C : ℝ)) K ha0 hK)
  have hb2 := decay_transfer _ _ _ hc hT2
    (qser_isBigO_atTop _ (-(D : ℝ) / (C : ℝ)) K ha0 hK)
  obtain ⟨hd1, -⟩ := mellin_entire_bounded _
    (qser_continuousOn _ (-(D : ℝ) / (C : ℝ)) K hK)
    (qser_isBigO_atTop _ (-(D : ℝ) / (C : ℝ)) K ha0 hK) hb1
  obtain ⟨hd2, -⟩ := mellin_entire_bounded _
    (qser_continuousOn _ ((A : ℝ) / (C : ℝ)) K hK)
    (qser_isBigO_atTop _ ((A : ℝ) / (C : ℝ)) K ha0 hK) hb2
  have e1 := entire_eq _ _ hL₁ hd1 (fun s hs => (hE₁ s hs).trans
    (mellin_qser_eq _ (-(D : ℝ) / (C : ℝ)) ha0 (h1 E) s hs).symm)
  have e2 := entire_eq _ _ hL₂ hd2 (fun s hs => (hE₂ s hs).trans
    (mellin_qser_eq _ ((A : ℝ) / (C : ℝ)) ha0 (h1 E) s hs).symm)
  rw [e1, e2]
  exact mellin_fe _ _ _ hc hT1 s

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2
