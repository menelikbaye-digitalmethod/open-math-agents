import OMAStatements.S_oeis_a359319

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OEIS_A359319_Proof

open Polynomial Filter MeasureTheory Real
open scoped Topology BigOperators

/-! ### Section 1: Elementary analytic and trigonometric bounds -/

private lemma sin_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ t := by
  exact Real.sin_le ht

private lemma one_sub_sq_div_two_le_cos {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 ≤ Real.cos t := by
  have hmono : MonotoneOn (fun x => Real.cos x - (1 - x ^ 2 / 2)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn)
    · intro x _
      exact ((Real.differentiableAt_cos).sub
        ((differentiableAt_const 1).sub ((differentiableAt_pow 2).div_const 2))).differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := le_of_lt (by simpa using hx)
      have h1 : HasDerivAt (fun y : ℝ => Real.cos y - (1 - y ^ 2 / 2))
          (-Real.sin x - (0 - ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2)) x :=
        (Real.hasDerivAt_cos x).sub
          ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2))
      rw [h1.deriv]
      norm_num
      linarith [Real.sin_le hx0]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simpa using h0

private lemma cos_le_exp_neg_sq_div_two {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 2) :
    Real.cos t ≤ Real.exp (-t ^ 2 / 2) := by
  have hsin : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2), x * Real.cos x ≤ Real.sin x := by
    have hmono : MonotoneOn (fun x => Real.sin x - x * Real.cos x) (Set.Icc 0 (Real.pi / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
      · intro x _
        exact ((Real.differentiableAt_sin).sub
          (differentiableAt_id.mul Real.differentiableAt_cos)).differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have h1 : HasDerivAt (fun y : ℝ => Real.sin y - y * Real.cos y)
            (Real.cos x - (1 * Real.cos x + x * (-Real.sin x))) x :=
          (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))
        rw [h1.deriv]
        have hsinx : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hx.1)
          (by linarith [hx.2, Real.pi_pos])
        nlinarith [hx.1]
    intro x hx
    have h0 := hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ hx hx.1
    simpa using h0
  have hanti : AntitoneOn (fun x => Real.cos x * Real.exp (x ^ 2 / 2)) (Set.Icc 0 (Real.pi / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
    · exact (Real.continuous_cos.mul (Real.continuous_exp.comp ((continuous_pow 2).div_const 2))).continuousOn
    · intro x _
      exact (Real.differentiableAt_cos.mul
        ((Real.differentiableAt_exp).comp x ((differentiableAt_pow 2).div_const 2))).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have h1 : HasDerivAt (fun y : ℝ => Real.cos y * Real.exp (y ^ 2 / 2))
          ((-Real.sin x) * Real.exp (x ^ 2 / 2) +
            Real.cos x * (Real.exp (x ^ 2 / 2) * (((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2))) x :=
        (Real.hasDerivAt_cos x).mul ((hasDerivAt_pow 2 x).div_const 2).exp
      rw [h1.deriv]
      norm_num
      have hle := hsin x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      have hexp : 0 ≤ Real.exp (x ^ 2 / 2) := (Real.exp_pos _).le
      nlinarith
  have h0 := hanti ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨ht0, ht1⟩ ht0
  simp only [Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.exp_zero, mul_one] at h0
  have hmul : Real.cos t * Real.exp (t ^ 2 / 2) * Real.exp (-t ^ 2 / 2) ≤ 1 * Real.exp (-t ^ 2 / 2) :=
    mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le
  rw [mul_assoc, ← Real.exp_add] at hmul
  have hzero : t ^ 2 / 2 + -t ^ 2 / 2 = 0 := by ring
  rw [hzero, Real.exp_zero, mul_one, one_mul] at hmul
  exact hmul

private lemma exp_neg_sq_div_two_sub_pow_four_le_cos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (-t ^ 2 / 2 - t ^ 4) ≤ Real.cos t := by
  have haux : ∀ x ∈ Set.Icc (0 : ℝ) 1, Real.sin x ≤ (x + 4 * x ^ 3) * Real.cos x := by
    have hmono : MonotoneOn (fun x => (x + 4 * x ^ 3) * Real.cos x - Real.sin x) (Set.Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact (((continuous_id.add (continuous_const.mul (continuous_pow 3))).mul
          Real.continuous_cos).sub Real.continuous_sin).continuousOn
      · intro x _
        exact (((differentiableAt_id.add
          ((differentiableAt_const 4).mul (differentiableAt_pow 3))).mul
          Real.differentiableAt_cos).sub Real.differentiableAt_sin).differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hp : HasDerivAt (fun y : ℝ => y + 4 * y ^ 3)
            (1 + 4 * (((3 : ℕ) : ℝ) * x ^ (3 - 1))) x :=
          (hasDerivAt_id x).add ((hasDerivAt_pow 3 x).const_mul 4)
        have h1 : HasDerivAt (fun y : ℝ => (y + 4 * y ^ 3) * Real.cos y - Real.sin y)
            (((1 + 4 * (((3 : ℕ) : ℝ) * x ^ (3 - 1))) * Real.cos x +
              (x + 4 * x ^ 3) * (-Real.sin x)) - Real.cos x) x :=
          (hp.mul (Real.hasDerivAt_cos x)).sub (Real.hasDerivAt_sin x)
        rw [h1.deriv]
        norm_num
        have hx0 : 0 ≤ x := le_of_lt hx.1
        have hx1 : x ≤ 1 := le_of_lt hx.2
        have hcos : 1 / 2 ≤ Real.cos x := by
          have := one_sub_sq_div_two_le_cos hx0
          nlinarith
        have hsin : Real.sin x ≤ x := Real.sin_le hx0
        have hprod : (x + 4 * x ^ 3) * Real.sin x ≤ (x + 4 * x ^ 3) * x :=
          mul_le_mul_of_nonneg_left hsin (by positivity)
        have hx2 : x ^ 2 ≤ 1 := by nlinarith
        have hx4 : x ^ 4 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
        nlinarith [sq_nonneg x]
    intro x hx
    have h0 := hmono ⟨le_rfl, zero_le_one⟩ hx hx.1
    simpa using h0
  have hmono : MonotoneOn (fun x => Real.cos x * Real.exp (x ^ 2 / 2 + x ^ 4)) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact (Real.continuous_cos.mul
        (Real.continuous_exp.comp (((continuous_pow 2).div_const 2).add (continuous_pow 4)))).continuousOn
    · intro x _
      exact (Real.differentiableAt_cos.mul
        ((Real.differentiableAt_exp).comp x
          (((differentiableAt_pow 2).div_const 2).add (differentiableAt_pow 4)))).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hp : HasDerivAt (fun y : ℝ => y ^ 2 / 2 + y ^ 4)
          (((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 + ((4 : ℕ) : ℝ) * x ^ (4 - 1)) x :=
        ((hasDerivAt_pow 2 x).div_const 2).add (hasDerivAt_pow 4 x)
      have h1 : HasDerivAt (fun y : ℝ => Real.cos y * Real.exp (y ^ 2 / 2 + y ^ 4))
          ((-Real.sin x) * Real.exp (x ^ 2 / 2 + x ^ 4) +
            Real.cos x * (Real.exp (x ^ 2 / 2 + x ^ 4) *
              (((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 + ((4 : ℕ) : ℝ) * x ^ (4 - 1)))) x :=
        (Real.hasDerivAt_cos x).mul hp.exp
      rw [h1.deriv]
      norm_num
      have hle := haux x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      have hexp : 0 ≤ Real.exp (x ^ 2 / 2 + x ^ 4) := (Real.exp_pos _).le
      nlinarith
  have h0 := hmono ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
  simp only [Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div,
    zero_pow (by norm_num : 4 ≠ 0), add_zero, Real.exp_zero, mul_one] at h0
  have hmul : 1 * Real.exp (-t ^ 2 / 2 - t ^ 4) ≤
      Real.cos t * Real.exp (t ^ 2 / 2 + t ^ 4) * Real.exp (-t ^ 2 / 2 - t ^ 4) :=
    mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le
  rw [mul_assoc, ← Real.exp_add] at hmul
  have hzero : t ^ 2 / 2 + t ^ 4 + (-t ^ 2 / 2 - t ^ 4) = 0 := by ring
  rw [hzero, Real.exp_zero, mul_one, one_mul] at hmul
  exact hmul

private lemma sum_pow_lower_bound (d n : ℕ) :
    (n : ℝ) ^ (d + 1) / (d + 1 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ d := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ((n + 1 : ℕ) : ℝ) ^ (d + 1) - (n : ℝ) ^ (d + 1) ≤ (d + 1 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ d := by
      have hint : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), x ^ d =
          (((n + 1 : ℕ) : ℝ) ^ (d + 1) - (n : ℝ) ^ (d + 1)) / (d + 1 : ℝ) := by
        rw [integral_pow]
      have hle : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), x ^ d ≤
          ∫ _ in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((n + 1 : ℕ) : ℝ) ^ d := by
        apply intervalIntegral.integral_mono_on (by push_cast; linarith)
        · exact (continuous_pow d).intervalIntegrable _ _
        · exact continuous_const.intervalIntegrable _ _
        · intro x hx
          exact pow_le_pow_left₀ (le_trans (Nat.cast_nonneg n) hx.1) hx.2 d
      rw [hint, intervalIntegral.integral_const, smul_eq_mul] at hle
      have hdiff : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      rw [hdiff, one_mul] at hle
      have hdpos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
      rwa [div_le_iff₀ hdpos, mul_comm] at hle
    have hsplit : ∑ k ∈ Finset.Icc 1 (n + 1), (k : ℝ) ^ d =
        (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ d) + ((n + 1 : ℕ) : ℝ) ^ d := by
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [hsplit]
    have hdpos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
    rw [div_le_iff₀ hdpos] at ih ⊢
    nlinarith

private lemma sum_pow_upper_bound (d n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ d ≤ ((n : ℝ) + 1) ^ (d + 1) / (d + 1 : ℝ) := by
  induction n with
  | zero =>
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, Nat.cast_zero, zero_add,
      one_pow]
    positivity
  | succ n ih =>
    have hstep : (d + 1 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ d ≤
        (((n + 1 : ℕ) : ℝ) + 1) ^ (d + 1) - ((n : ℝ) + 1) ^ (d + 1) := by
      have hint : ∫ x in ((n : ℝ) + 1)..(((n + 1 : ℕ) : ℝ) + 1), x ^ d =
          ((((n + 1 : ℕ) : ℝ) + 1) ^ (d + 1) - ((n : ℝ) + 1) ^ (d + 1)) / (d + 1 : ℝ) := by
        rw [integral_pow]
      have hle : ∫ _ in ((n : ℝ) + 1)..(((n + 1 : ℕ) : ℝ) + 1), ((n + 1 : ℕ) : ℝ) ^ d ≤
          ∫ x in ((n : ℝ) + 1)..(((n + 1 : ℕ) : ℝ) + 1), x ^ d := by
        apply intervalIntegral.integral_mono_on (by push_cast; linarith)
        · exact continuous_const.intervalIntegrable _ _
        · exact (continuous_pow d).intervalIntegrable _ _
        · intro x hx
          have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          exact pow_le_pow_left₀ (by positivity) hx.1 d
      rw [hint, intervalIntegral.integral_const, smul_eq_mul] at hle
      have hdiff : (((n + 1 : ℕ) : ℝ) + 1) - ((n : ℝ) + 1) = 1 := by push_cast; ring
      rw [hdiff, one_mul] at hle
      have hdpos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
      rwa [le_div_iff₀ hdpos, mul_comm] at hle
    have hsplit : ∑ k ∈ Finset.Icc 1 (n + 1), (k : ℝ) ^ d =
        (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ d) + ((n + 1 : ℕ) : ℝ) ^ d := by
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [hsplit]
    have hdpos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
    rw [le_div_iff₀ hdpos] at ih ⊢
    nlinarith

private lemma tendsto_rpow_mul_exp_neg_rpow {a c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ a * Real.exp (-c * (n : ℝ) ^ α)) atTop (nhds 0) := by
  -- Use x = c * n^α → ∞ and x^(a/α) * exp(-x) → 0
  have ht1 : Tendsto (fun n : ℕ => c * (n : ℝ) ^ α) atTop atTop :=
    Tendsto.const_mul_atTop hc ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)
  have ht2 : Tendsto (fun x : ℝ => x ^ (a / α) * Real.exp (-x)) atTop (nhds 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a / α) 1 zero_lt_one
    simpa [neg_one_mul] using h
  have ht3 : Tendsto (fun n : ℕ => (c * (n : ℝ) ^ α) ^ (a / α) * Real.exp (-(c * (n : ℝ) ^ α)))
      atTop (nhds 0) := ht2.comp ht1
  have ht4 : Tendsto (fun n : ℕ => c ^ (-(a / α)) *
      ((c * (n : ℝ) ^ α) ^ (a / α) * Real.exp (-(c * (n : ℝ) ^ α)))) atTop (nhds 0) := by
    simpa using ht3.const_mul (c ^ (-(a / α)))
  refine ht4.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Real.mul_rpow hc.le (Real.rpow_nonneg hn0.le _)]
  rw [← Real.rpow_mul hn0.le, mul_div_cancel₀ _ hα.ne']
  rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul]
  ring_nf

/-! ### Section 2: Fourier integral representation -/

private noncomputable def P (m n : ℕ) : ℕ[X] :=
  ∏ k ∈ Finset.Icc 1 n, (1 + (X : ℕ[X]) ^ (k ^ m))

private def S (m n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, k ^ m

private noncomputable def F (m n : ℕ) (u : ℝ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 n, Real.cos (((k ^ m : ℕ) : ℝ) * u)

private lemma F_even (m n : ℕ) (u : ℝ) : F m n (-u) = F m n u := by
  simp [F, mul_neg, Real.cos_neg]

private lemma continuous_F (m n : ℕ) : Continuous (F m n) := by
  unfold F
  exact continuous_finsetProd _ (fun k _ => Real.continuous_cos.comp (continuous_const.mul continuous_id))

private lemma integral_exp_two_int_mul (d : ℤ) :
    ∫ u in (-Real.pi / 2)..(Real.pi / 2), Complex.exp (Complex.I * ((2 * d : ℤ) : ℝ) * u) =
      if d = 0 then (Real.pi : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp only [mul_zero, Int.cast_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, ↓reduceIte]
    have : (Real.pi / 2 - (-Real.pi / 2) : ℝ) = Real.pi := by ring
    rw [Complex.real_smul, mul_one, this]
  · simp only [hd, ↓reduceIte]
    set c : ℂ := Complex.I * (((2 * d : ℤ) : ℝ) : ℂ)
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, Complex.I_ne_zero, false_or, Complex.ofReal_eq_zero,
        Int.cast_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
      exact hd
    have hderiv : ∀ u ∈ Set.uIcc (-Real.pi / 2) (Real.pi / 2),
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) (Complex.exp (c * (u : ℂ))) u := by
      intro u _
      have hC : HasDerivAt (fun z : ℂ => Complex.exp (c * z) / c) (Complex.exp (c * (u : ℂ))) (u : ℂ) := by
        have h1 : HasDerivAt (fun z : ℂ => c * z) (c * 1) (u : ℂ) :=
          (hasDerivAt_id (u : ℂ)).const_mul c
        have h2 : HasDerivAt (fun z : ℂ => Complex.exp (c * z)) (Complex.exp (c * (u : ℂ)) * (c * 1)) (u : ℂ) :=
          h1.cexp
        simpa [mul_one, mul_div_cancel_right₀ _ hc] using h2.div_const c
      exact hC.comp_ofReal
    have hint : IntervalIntegrable (fun u : ℝ => Complex.exp (c * (u : ℂ))) volume (-Real.pi / 2) (Real.pi / 2) := by
      exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hfun : (fun u : ℝ => Complex.exp (Complex.I * (((2 * d : ℤ) : ℝ) : ℂ) * (u : ℂ))) =
        (fun u : ℝ => Complex.exp (c * (u : ℂ))) := by
      ext u; simp only [c]
    rw [hfun, heq]
    have h1 : c * ((Real.pi / 2 : ℝ) : ℂ) = (d : ℂ) * (Real.pi * Complex.I) := by
      simp only [c]
      push_cast
      ring
    have h2 : c * ((-Real.pi / 2 : ℝ) : ℂ) = (-(d : ℂ)) * (Real.pi * Complex.I) := by
      simp only [c]
      push_cast
      ring
    rw [h1, h2]
    have hexp1 : Complex.exp ((d : ℂ) * (Real.pi * Complex.I)) = (-1 : ℂ) ^ d := by
      rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hexp2 : Complex.exp (-(d : ℂ) * (Real.pi * Complex.I)) = (-1 : ℂ) ^ (-d) := by
      have : -(d : ℂ) * (Real.pi * Complex.I) = ((-d : ℤ) : ℂ) * (Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hinv : ((-1 : ℂ) ^ d)⁻¹ = (-1 : ℂ) ^ d := by
      rw [← zpow_neg]
      rcases Int.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h2k : (k + k : ℤ) = 2 * k := by ring
        rw [h2k, show -(2 * k) = 2 * (-k) by ring, zpow_mul, zpow_mul]
        norm_num
      · have hneg : -(2 * k + 1) = 2 * (-k - 1) + 1 := by ring
        rw [hneg, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0),
          zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul, zpow_mul]
        norm_num
    rw [hexp1, hexp2, zpow_neg, hinv, sub_self]

private lemma coeff_eq_fourier_integral (m n j : ℕ) :
    ((P m n).coeff j : ℝ) = (2 ^ n * 2 / Real.pi) *
      ∫ u in (0 : ℝ)..(Real.pi / 2),
        F m n u * Real.cos ((((S m n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) * u) := by
  -- Step 1: Complex identity for the integrand
  have hpoint : ∀ u : ℝ,
      ((2 ^ n : ℝ) : ℂ) * (F m n u : ℂ) *
        Complex.exp (Complex.I * ((((S m n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) : ℂ) * u) =
      ∑ r ∈ (P m n).support, ((P m n).coeff r : ℂ) *
        Complex.exp (Complex.I * (((2 * ((r : ℤ) - (j : ℤ)) : ℤ) : ℝ) : ℂ) * u) := by
    intro u
    have hprod : ((2 ^ n : ℝ) : ℂ) * (F m n u : ℂ) =
        Complex.exp (-Complex.I * ((S m n : ℕ) : ℂ) * u) *
          ∏ k ∈ Finset.Icc 1 n, (1 + Complex.exp (2 * Complex.I * ((k ^ m : ℕ) : ℂ) * u)) := by
      have hcard : (Finset.Icc 1 n).card = n := by simp
      have h2n : ((2 ^ n : ℝ) : ℂ) = ∏ _k ∈ Finset.Icc 1 n, (2 : ℂ) := by
        rw [Finset.prod_const, hcard]
        push_cast
        rfl
      rw [h2n]
      simp only [F, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
      have hexpS : Complex.exp (-Complex.I * ((S m n : ℕ) : ℂ) * u) =
          ∏ k ∈ Finset.Icc 1 n, Complex.exp (-Complex.I * ((k ^ m : ℕ) : ℂ) * u) := by
        rw [← Complex.exp_sum]
        congr 1
        simp only [S, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
      rw [hexpS, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro k _
      rw [Complex.ofReal_cos, Complex.cos]
      have h1 : Complex.exp (-Complex.I * ((k ^ m : ℕ) : ℂ) * u) *
          Complex.exp (2 * Complex.I * ((k ^ m : ℕ) : ℂ) * u) =
          Complex.exp (((((k ^ m : ℕ) : ℝ) * u : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have h2 : Complex.exp (-Complex.I * ((k ^ m : ℕ) : ℂ) * u) =
          Complex.exp (-(((((k ^ m : ℕ) : ℝ) * u : ℝ) : ℂ) * Complex.I)) := by
        congr 1
        push_cast
        ring
      rw [mul_add, mul_one, h1, h2]
      ring
    rw [hprod]
    have heval : ∏ k ∈ Finset.Icc 1 n, (1 + Complex.exp (2 * Complex.I * ((k ^ m : ℕ) : ℂ) * u)) =
        ∑ r ∈ (P m n).support, ((P m n).coeff r : ℂ) *
          Complex.exp (2 * Complex.I * (r : ℂ) * u) := by
      have h := Polynomial.eval₂_eq_sum (f := algebraMap ℕ ℂ) (p := P m n)
        (x := Complex.exp (2 * Complex.I * u))
      have hprod_eval : (P m n).eval₂ (algebraMap ℕ ℂ) (Complex.exp (2 * Complex.I * u)) =
          ∏ k ∈ Finset.Icc 1 n, (1 + Complex.exp (2 * Complex.I * ((k ^ m : ℕ) : ℂ) * u)) := by
        simp only [P, Polynomial.eval₂_finsetProd, Polynomial.eval₂_add, Polynomial.eval₂_one,
          Polynomial.eval₂_pow, Polynomial.eval₂_X]
        apply Finset.prod_congr rfl
        intro k _
        rw [← Complex.exp_nat_mul]
        congr 2
        ring
      rw [← hprod_eval, h]
      apply Finset.sum_congr rfl
      intro r _
      simp only [eq_natCast, ← Complex.exp_nat_mul]
      congr 2
      ring
    rw [heval, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    have hrearr : ∀ a b c d : ℂ, a * (c * b) * d = c * (a * (b * d)) := fun _ _ _ _ => by ring
    rw [hrearr, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  -- Step 2: Integrate from -π/2 to π/2
  have hint_eq : ∫ u in (-Real.pi / 2)..(Real.pi / 2),
      ((2 ^ n : ℝ) : ℂ) * (F m n u : ℂ) *
        Complex.exp (Complex.I * ((((S m n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) : ℂ) * u) =
      ((P m n).coeff j : ℂ) * (Real.pi : ℂ) := by
    simp_rw [hpoint]
    rw [intervalIntegral.integral_finsetSum]
    · have hsum : ∑ r ∈ (P m n).support,
          ∫ u in (-Real.pi / 2)..(Real.pi / 2),
            ((P m n).coeff r : ℂ) *
              Complex.exp (Complex.I * (((2 * ((r : ℤ) - (j : ℤ)) : ℤ) : ℝ) : ℂ) * u) =
          ∑ r ∈ (P m n).support,
            ((P m n).coeff r : ℂ) * (if (r : ℤ) - (j : ℤ) = 0 then (Real.pi : ℂ) else 0) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [intervalIntegral.integral_const_mul, integral_exp_two_int_mul]
      rw [hsum]
      by_cases hj : j ∈ (P m n).support
      · rw [Finset.sum_eq_single j]
        · simp
        · intro r _ hr
          have : (r : ℤ) - (j : ℤ) ≠ 0 := by omega
          simp [this]
        · intro h; exact absurd hj h
      · have hcz : (P m n).coeff j = 0 := by
          simpa [Polynomial.mem_support_iff] using hj
        rw [hcz, Nat.cast_zero, zero_mul]
        apply Finset.sum_eq_zero
        intro r hr
        have : r ≠ j := fun h => hj (h ▸ hr)
        have : (r : ℤ) - (j : ℤ) ≠ 0 := by omega
        simp [this]
    · intro r _
      exact (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  -- Step 3: Take real parts
  have hre : (∫ u in (-Real.pi / 2)..(Real.pi / 2),
      ((2 ^ n : ℝ) : ℂ) * (F m n u : ℂ) *
        Complex.exp (Complex.I * ((((S m n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) : ℂ) * u)).re =
      ((P m n).coeff j : ℝ) * Real.pi := by
    rw [hint_eq]
    simp
  have hcont_c : IntervalIntegrable (fun u : ℝ =>
      ((2 ^ n : ℝ) : ℂ) * (F m n u : ℂ) *
        Complex.exp (Complex.I * ((((S m n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) : ℂ) * u))
      volume (-Real.pi / 2) (Real.pi / 2) := by
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_F m n))).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  have hre_comm := Complex.reCLM.intervalIntegral_comp_comm hcont_c
  simp only [Complex.reCLM_apply] at hre_comm
  rw [← hre_comm] at hre
  have hre_point : ∀ u : ℝ,
      (((2 ^ n : ℝ) : ℂ) * (F m n u : ℂ) *
        Complex.exp (Complex.I * ((((S m n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) : ℂ) * u)).re =
      2 ^ n * (F m n u * Real.cos ((((S m n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) * u)) := by
    intro u
    have h1 : (((2 ^ n : ℝ) : ℂ) * (F m n u : ℂ)) = ((2 ^ n * F m n u : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h1, Complex.re_ofReal_mul]
    have h2 : Complex.I * ((((S m n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) : ℂ) * (u : ℂ) =
        (((((S m n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) * u : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h2, Complex.exp_ofReal_mul_I_re]
    ring
  simp_rw [hre_point] at hre
  rw [intervalIntegral.integral_const_mul] at hre
  -- Step 4: Fold even integral [-π/2, π/2] to 2 * [0, π/2]
  have heven : ∫ u in (-Real.pi / 2)..(Real.pi / 2),
      F m n u * Real.cos ((((S m n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) * u) =
      2 * ∫ u in (0 : ℝ)..(Real.pi / 2),
        F m n u * Real.cos ((((S m n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) * u) := by
    have hcont : Continuous (fun u : ℝ =>
        F m n u * Real.cos ((((S m n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) * u)) :=
      (continuous_F m n).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-Real.pi / 2) 0) (hcont.intervalIntegrable 0 (Real.pi / 2))]
    have hsymm : ∫ u in (-Real.pi / 2)..(0 : ℝ),
        F m n u * Real.cos ((((S m n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) * u) =
        ∫ u in (0 : ℝ)..(Real.pi / 2),
          F m n u * Real.cos ((((S m n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) * u) := by
      have hsub := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi / 2)
        (f := fun u : ℝ => F m n u * Real.cos ((((S m n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) * u))
      simp only [neg_zero, F_even, mul_neg, Real.cos_neg] at hsub
      simpa [neg_div] using hsub.symm
    rw [hsymm]
    ring
  rw [heven] at hre
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi] at hre ⊢
  linarith

private lemma maxCoeff_le_fourier {m n : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hηpi : η ≤ Real.pi / 2)
    (hFnn : ∀ u ∈ Set.Icc 0 η, 0 ≤ F m n u) :
    (OMA.S_oeis_a359319.maxCoeff m n : ℝ) ≤
      (2 ^ n * 2 / Real.pi) *
        ((∫ u in (0 : ℝ)..η, F m n u) + ∫ u in η..(Real.pi / 2), |F m n u|) := by
  have hcontF : Continuous (F m n) := continuous_F m n
  have hcontAbs : Continuous (fun u => |F m n u|) := continuous_abs.comp hcontF
  have hsplit : ∫ u in (0 : ℝ)..(Real.pi / 2), |F m n u| =
      (∫ u in (0 : ℝ)..η, F m n u) + ∫ u in η..(Real.pi / 2), |F m n u| := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcontAbs.intervalIntegrable 0 η) (hcontAbs.intervalIntegrable η (Real.pi / 2))]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hη0] at hu
    exact abs_of_nonneg (hFnn u hu)
  rw [← hsplit]
  have hbound : ∀ j : ℕ, ((P m n).coeff j : ℝ) ≤
      (2 ^ n * 2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), |F m n u| := by
    intro j
    rw [coeff_eq_fourier_integral]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    · exact (hcontF.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    · exact hcontAbs.intervalIntegrable _ _
    · intro u _
      calc F m n u * Real.cos ((((S m n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) * u)
          ≤ |F m n u * Real.cos ((((S m n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) * u)| := le_abs_self _
        _ = |F m n u| * |Real.cos ((((S m n : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) * u)| := abs_mul _ _
        _ ≤ |F m n u| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
        _ = |F m n u| := mul_one _
  have hrhs_nn : 0 ≤ (2 ^ n * 2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), |F m n u| := by
    apply mul_nonneg (by positivity)
    exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun u _ => abs_nonneg _)
  unfold OMA.S_oeis_a359319.maxCoeff
  change (((P m n).support.sup (P m n).coeff : ℕ) : ℝ) ≤ _
  by_cases hne : (P m n).support.Nonempty
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup (P m n).support hne (P m n).coeff
    rw [hj]
    exact hbound j
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simpa using hrhs_nn

private lemma fourier_le_maxCoeff {m n : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hηpi : η ≤ Real.pi / 2)
    (hFnn : ∀ u ∈ Set.Icc 0 η, 0 ≤ F m n u) :
    (2 ^ n * 2 / Real.pi) *
        (Real.cos η * (∫ u in (0 : ℝ)..η, F m n u) - ∫ u in η..(Real.pi / 2), |F m n u|) ≤
      (OMA.S_oeis_a359319.maxCoeff m n : ℝ) := by
  set j₀ := S m n / 2
  have hle_max : ((P m n).coeff j₀ : ℝ) ≤ (OMA.S_oeis_a359319.maxCoeff m n : ℝ) := by
    norm_cast
    unfold OMA.S_oeis_a359319.maxCoeff
    change (P m n).coeff j₀ ≤ (P m n).support.sup (P m n).coeff
    by_cases h : (P m n).coeff j₀ = 0
    · simp [h]
    · exact Finset.le_sup (f := (P m n).coeff) (Polynomial.mem_support_iff.mpr h)
  refine le_trans ?_ hle_max
  rw [coeff_eq_fourier_integral m n j₀]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hcontF : Continuous (F m n) := continuous_F m n
  have hcontAbs : Continuous (fun u => |F m n u|) := continuous_abs.comp hcontF
  set d₀ : ℤ := (S m n : ℤ) - 2 * (j₀ : ℤ)
  have hd0 : d₀ = 0 ∨ d₀ = 1 := by omega
  have hcont_int : Continuous (fun u : ℝ => F m n u * Real.cos ((d₀ : ℝ) * u)) :=
    hcontF.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_int.intervalIntegrable 0 η) (hcont_int.intervalIntegrable η (Real.pi / 2))]
  have h1 : Real.cos η * (∫ u in (0 : ℝ)..η, F m n u) ≤
      ∫ u in (0 : ℝ)..η, F m n u * Real.cos ((d₀ : ℝ) * u) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hη0
    · exact (continuous_const.mul hcontF).intervalIntegrable _ _
    · exact hcont_int.intervalIntegrable _ _
    · intro u hu
      have hcos : Real.cos η ≤ Real.cos ((d₀ : ℝ) * u) := by
        rcases hd0 with h0 | h1
        · rw [h0, Int.cast_zero, zero_mul, Real.cos_zero]
          exact Real.cos_le_one _
        · rw [h1, Int.cast_one, one_mul]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨hu.1, le_trans hu.2 (by linarith [Real.pi_pos])⟩
            ⟨hη0, by linarith [Real.pi_pos]⟩ hu.2
      nlinarith [hFnn u hu]
  have h2 : -(∫ u in η..(Real.pi / 2), |F m n u|) ≤
      ∫ u in η..(Real.pi / 2), F m n u * Real.cos ((d₀ : ℝ) * u) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_mono_on hηpi
    · exact hcontAbs.neg.intervalIntegrable _ _
    · exact hcont_int.intervalIntegrable _ _
    · intro u _
      have habs : |F m n u * Real.cos ((d₀ : ℝ) * u)| ≤ |F m n u| := by
        rw [abs_mul]
        calc |F m n u| * |Real.cos ((d₀ : ℝ) * u)| ≤ |F m n u| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
          _ = |F m n u| := mul_one _
      linarith [neg_abs_le (F m n u * Real.cos ((d₀ : ℝ) * u))]
  linarith

/-! ### Section 3: Main integral asymptotics -/

private noncomputable def η (m n : ℕ) : ℝ :=
  (n : ℝ) ^ (-(m : ℝ) - 3 / 8)

private noncomputable def V (m n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (2 * m)

private noncomputable def W (m n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (4 * m)

private lemma eta_pos {m n : ℕ} (hn : 1 ≤ n) : 0 < η m n := by
  unfold η
  have : (0 : ℝ) < (n : ℝ) := by positivity
  exact Real.rpow_pos_of_pos this _

private lemma tendsto_eta (m : ℕ) : Tendsto (η m) atTop (nhds 0) := by
  have hpos : (0 : ℝ) < (m : ℝ) + 3 / 8 := by positivity
  refine ((tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop).congr (fun n => ?_)
  simp only [Function.comp_apply, η]
  congr 1; ring

private lemma pow_mul_eta_le_one {m n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ((k ^ m : ℕ) : ℝ) * η m n ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hk' : ((k ^ m : ℕ) : ℝ) ≤ (n : ℝ) ^ (m : ℝ) := by
    rw [Nat.cast_pow, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hk) m
  calc ((k ^ m : ℕ) : ℝ) * η m n
      ≤ (n : ℝ) ^ (m : ℝ) * (n : ℝ) ^ (-(m : ℝ) - 3 / 8) :=
        mul_le_mul_of_nonneg_right hk' (eta_pos hn).le
    _ = (n : ℝ) ^ ((m : ℝ) + (-(m : ℝ) - 3 / 8)) := (Real.rpow_add hn0 _ _).symm
    _ = (n : ℝ) ^ (-(3 / 8 : ℝ)) := by congr 1; ring
    _ ≤ (1 : ℝ) ^ (-(3 / 8 : ℝ)) := by
        exact Real.rpow_le_rpow_of_nonpos zero_lt_one hn1 (by norm_num)
    _ = 1 := Real.one_rpow _

private lemma F_nonneg_on_Icc_eta {m n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ η m n) :
    0 ≤ F m n u := by
  unfold F
  apply Finset.prod_nonneg
  intro k hk
  rw [Finset.mem_Icc] at hk
  apply Real.cos_nonneg_of_mem_Icc
  constructor
  · have : 0 ≤ ((k ^ m : ℕ) : ℝ) * u := by positivity
    linarith [Real.pi_pos]
  · calc ((k ^ m : ℕ) : ℝ) * u ≤ ((k ^ m : ℕ) : ℝ) * η m n :=
          mul_le_mul_of_nonneg_left hu1 (Nat.cast_nonneg _)
      _ ≤ 1 := pow_mul_eta_le_one hn hk.2
      _ ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]

private lemma F_le_exp_V {m n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ η m n) :
    F m n u ≤ Real.exp (-(V m n / 2) * u ^ 2) := by
  have h1 : F m n u ≤ ∏ k ∈ Finset.Icc 1 n, Real.exp (-(((k ^ m : ℕ) : ℝ) * u) ^ 2 / 2) := by
    unfold F
    apply Finset.prod_le_prod
    · intro k hk
      rw [Finset.mem_Icc] at hk
      apply Real.cos_nonneg_of_mem_Icc
      constructor
      · have : 0 ≤ ((k ^ m : ℕ) : ℝ) * u := by positivity
        linarith [Real.pi_pos]
      · calc ((k ^ m : ℕ) : ℝ) * u ≤ ((k ^ m : ℕ) : ℝ) * η m n :=
              mul_le_mul_of_nonneg_left hu1 (Nat.cast_nonneg _)
          _ ≤ 1 := pow_mul_eta_le_one hn hk.2
          _ ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    · intro k hk
      rw [Finset.mem_Icc] at hk
      apply cos_le_exp_neg_sq_div_two (by positivity)
      calc ((k ^ m : ℕ) : ℝ) * u ≤ ((k ^ m : ℕ) : ℝ) * η m n :=
            mul_le_mul_of_nonneg_left hu1 (Nat.cast_nonneg _)
        _ ≤ 1 := pow_mul_eta_le_one hn hk.2
        _ ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  refine le_trans h1 ?_
  rw [← Real.exp_sum]
  apply le_of_eq
  congr 1
  simp_rw [show ∀ k : ℕ, -(((k ^ m : ℕ) : ℝ) * u) ^ 2 / 2 = -(u ^ 2 / 2) * (k : ℝ) ^ (2 * m) by
    intro k; push_cast; rw [mul_pow, ← pow_mul, mul_comm m 2]; ring]
  rw [← Finset.mul_sum]
  unfold V
  ring

private lemma exp_V_W_le_F {m n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ η m n) :
    Real.exp (-((n : ℝ) ^ (-(1 / 2 : ℝ)))) * Real.exp (-(V m n / 2) * u ^ 2) ≤ F m n u := by
  have h1 : ∏ k ∈ Finset.Icc 1 n,
      Real.exp (-(((k ^ m : ℕ) : ℝ) * u) ^ 2 / 2 - (((k ^ m : ℕ) : ℝ) * u) ^ 4) ≤ F m n u := by
    unfold F
    apply Finset.prod_le_prod
    · intro k _; exact (Real.exp_pos _).le
    · intro k hk
      rw [Finset.mem_Icc] at hk
      apply exp_neg_sq_div_two_sub_pow_four_le_cos (by positivity)
      calc ((k ^ m : ℕ) : ℝ) * u ≤ ((k ^ m : ℕ) : ℝ) * η m n :=
            mul_le_mul_of_nonneg_left hu1 (Nat.cast_nonneg _)
        _ ≤ 1 := pow_mul_eta_le_one hn hk.2
  refine le_trans ?_ h1
  rw [← Real.exp_add, ← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hsum : ∑ k ∈ Finset.Icc 1 n,
      (-(((k ^ m : ℕ) : ℝ) * u) ^ 2 / 2 - (((k ^ m : ℕ) : ℝ) * u) ^ 4) =
      -(V m n / 2) * u ^ 2 - W m n * u ^ 4 := by
    rw [Finset.sum_sub_distrib]
    congr 1
    · simp_rw [show ∀ k : ℕ, -(((k ^ m : ℕ) : ℝ) * u) ^ 2 / 2 = -(u ^ 2 / 2) * (k : ℝ) ^ (2 * m) by
        intro k; push_cast; rw [mul_pow, ← pow_mul, mul_comm m 2]; ring]
      rw [← Finset.mul_sum]
      unfold V
      ring
    · simp_rw [show ∀ k : ℕ, (((k ^ m : ℕ) : ℝ) * u) ^ 4 = u ^ 4 * (k : ℝ) ^ (4 * m) by
        intro k; push_cast; rw [mul_pow, ← pow_mul, mul_comm m 4]; ring]
      rw [← Finset.mul_sum]
      unfold W
      ring
  rw [hsum]
  have hW : W m n ≤ (n : ℝ) ^ (4 * m + 1) := by
    unfold W
    calc ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (4 * m)
        ≤ ∑ _k ∈ Finset.Icc 1 n, (n : ℝ) ^ (4 * m) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_Icc] at hk
          exact pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hk.2) _
      _ = (n : ℝ) * (n : ℝ) ^ (4 * m) := by simp
      _ = (n : ℝ) ^ (4 * m + 1) := by rw [pow_succ']
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hWu : W m n * u ^ 4 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc W m n * u ^ 4
        ≤ (n : ℝ) ^ (4 * m + 1) * (η m n) ^ 4 := by
          apply mul_le_mul hW (pow_le_pow_left₀ hu0 hu1 4) (pow_nonneg hu0 4) (by positivity)
      _ = (n : ℝ) ^ ((4 * m + 1 : ℕ) : ℝ) * ((n : ℝ) ^ (-(m : ℝ) - 3 / 8)) ^ ((4 : ℕ) : ℝ) := by
          unfold η
          rw [Real.rpow_natCast, Real.rpow_natCast]
      _ = (n : ℝ) ^ ((4 * m + 1 : ℕ) : ℝ) * (n : ℝ) ^ ((-(m : ℝ) - 3 / 8) * ((4 : ℕ) : ℝ)) := by
          rw [← Real.rpow_mul hn0.le]
      _ = (n : ℝ) ^ (((4 * m + 1 : ℕ) : ℝ) + (-(m : ℝ) - 3 / 8) * ((4 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hn0]
      _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          congr 1; push_cast; ring
  linarith

private lemma tendsto_V_div (m : ℕ) :
    Tendsto (fun n : ℕ => V m n / (n : ℝ) ^ (2 * m + 1)) atTop (nhds (1 / (2 * (m : ℝ) + 1))) := by
  have hlow : ∀ᶠ n : ℕ in atTop,
      1 / (2 * (m : ℝ) + 1) ≤ V m n / (n : ℝ) ^ (2 * m + 1) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) ^ (2 * m + 1) := by positivity
    rw [le_div_iff₀ hn0]
    have h := sum_pow_lower_bound (2 * m) n
    push_cast at h
    unfold V
    linarith [show 1 / (2 * (m : ℝ) + 1) * (n : ℝ) ^ (2 * m + 1) =
      (n : ℝ) ^ (2 * m + 1) / (2 * (m : ℝ) + 1) by ring]
  have hup : ∀ᶠ n : ℕ in atTop,
      V m n / (n : ℝ) ^ (2 * m + 1) ≤
        (((n : ℝ) + 1) / (n : ℝ)) ^ (2 * m + 1) / (2 * (m : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) ^ (2 * m + 1) := by positivity
    have h := sum_pow_upper_bound (2 * m) n
    push_cast at h
    unfold V
    rw [div_pow, div_div, mul_comm ((n : ℝ) ^ (2 * m + 1)), ← div_div]
    exact div_le_div_of_nonneg_right h hn0.le
  have ht_up : Tendsto (fun n : ℕ => (((n : ℝ) + 1) / (n : ℝ)) ^ (2 * m + 1) / (2 * (m : ℝ) + 1))
      atTop (nhds (1 / (2 * (m : ℝ) + 1))) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
      have : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn0]
      refine (Tendsto.congr' (this.mono (fun _ h => h.symm)) ?_)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_one_div_atTop_nhds_zero_nat)
    simpa [one_pow] using (h1.pow (2 * m + 1)).div_const (2 * (m : ℝ) + 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_up hlow hup

private lemma tendsto_gaussian_Ioi :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, Real.exp (-t ^ 2)) atTop (nhds (Real.sqrt Real.pi / 2)) := by
  have hint : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq zero_lt_one
  have hfull : Tendsto (fun T : ℝ => ∫ t in (-T)..T, Real.exp (-t ^ 2)) atTop (nhds (Real.sqrt Real.pi)) := by
    have h := intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
    have hg : ∫ t : ℝ, Real.exp (-t ^ 2) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    rwa [hg] at h
  have hcont : Continuous (fun t : ℝ => Real.exp (-t ^ 2)) :=
    Real.continuous_exp.comp (continuous_pow 2).neg
  have heven : ∀ T : ℝ, (∫ t in (-T)..T, Real.exp (-t ^ 2)) / 2 =
      ∫ t in (0 : ℝ)..T, Real.exp (-t ^ 2) := by
    intro T
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-T) 0) (hcont.intervalIntegrable 0 T)]
    have hsymm : ∫ t in (-T)..(0 : ℝ), Real.exp (-t ^ 2) = ∫ t in (0 : ℝ)..T, Real.exp (-t ^ 2) := by
      have hsub := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T)
        (f := fun t : ℝ => Real.exp (-t ^ 2))
      simp only [neg_zero, neg_sq] at hsub
      exact hsub.symm
    rw [hsymm]
    ring
  exact (hfull.div_const 2).congr heven

private lemma tendsto_main_integral (m : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((m : ℝ) + 1 / 2) * ∫ u in (0 : ℝ)..(η m n), F m n u)
      atTop (nhds (Real.sqrt (Real.pi * (2 * (m : ℝ) + 1) / 2))) := by
  set J : ℕ → ℝ := fun n => ∫ u in (0 : ℝ)..(η m n), Real.exp (-(V m n / 2) * u ^ 2)
  have hJ_eq : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((m : ℝ) + 1 / 2) * J n =
        Real.sqrt (2 / (V m n / (n : ℝ) ^ (2 * m + 1))) *
          ∫ t in (0 : ℝ)..(Real.sqrt (V m n / 2) * η m n), Real.exp (-t ^ 2) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hVpos : 0 < V m n := by
      have := sum_pow_lower_bound (2 * m) n
      have hpos : (0 : ℝ) < (n : ℝ) ^ (2 * m + 1) / (2 * m + 1 : ℝ) := by positivity
      unfold V
      push_cast at this
      linarith
    set c := Real.sqrt (V m n / 2)
    have hcpos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hsub : J n = (1 / c) * ∫ t in (0 : ℝ)..(c * η m n), Real.exp (-t ^ 2) := by
      unfold J
      have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := η m n)
        (f := fun t : ℝ => Real.exp (-t ^ 2)) hcpos.ne'
      simp only [mul_zero, smul_eq_mul] at h
      have hsq : ∀ u : ℝ, Real.exp (-(c * u) ^ 2) = Real.exp (-(V m n / 2) * u ^ 2) := by
        intro u
        congr 1
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      simp_rw [hsq] at h
      rw [h, one_div]
    rw [hsub, ← mul_assoc]
    congr 1
    have hrpow : (n : ℝ) ^ ((m : ℝ) + 1 / 2) = Real.sqrt ((n : ℝ) ^ (2 * m + 1)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      congr 1; push_cast; ring
    rw [hrpow, mul_one_div, ← Real.sqrt_div (by positivity)]
    congr 1
    field_simp [hVpos.ne']
  -- Limit of the prefactor
  have hpref : Tendsto (fun n : ℕ => Real.sqrt (2 / (V m n / (n : ℝ) ^ (2 * m + 1))))
      atTop (nhds (Real.sqrt (2 * (2 * (m : ℝ) + 1)))) := by
    have h1 := (tendsto_const_nhds (x := (2 : ℝ))).div (tendsto_V_div m) (by positivity)
    have h2 : 2 / (1 / (2 * (m : ℝ) + 1)) = 2 * (2 * (m : ℝ) + 1) := by field_simp
    rw [h2] at h1
    exact (Real.continuous_sqrt.tendsto _).comp h1
  -- Limit of the upper integration bound to +∞
  have hupper : Tendsto (fun n : ℕ => Real.sqrt (V m n / 2) * η m n) atTop atTop := by
    have hlb : ∀ᶠ n : ℕ in atTop,
        (1 / Real.sqrt (2 * (2 * (m : ℝ) + 1))) * (n : ℝ) ^ (1 / 8 : ℝ) ≤
          Real.sqrt (V m n / 2) * η m n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
      have hV := sum_pow_lower_bound (2 * m) n
      push_cast at hV
      have hV2 : (n : ℝ) ^ (2 * m + 1) / (2 * (2 * (m : ℝ) + 1)) ≤ V m n / 2 := by
        unfold V
        rw [show (n : ℝ) ^ (2 * m + 1) / (2 * (2 * (m : ℝ) + 1)) =
          ((n : ℝ) ^ (2 * m + 1) / (2 * (m : ℝ) + 1)) / 2 by
            have : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
            field_simp [this]]
        linarith
      have hsq : Real.sqrt ((n : ℝ) ^ (2 * m + 1) / (2 * (2 * (m : ℝ) + 1))) ≤
          Real.sqrt (V m n / 2) := Real.sqrt_le_sqrt hV2
      have hsimp : Real.sqrt ((n : ℝ) ^ (2 * m + 1) / (2 * (2 * (m : ℝ) + 1))) * η m n =
          (1 / Real.sqrt (2 * (2 * (m : ℝ) + 1))) * (n : ℝ) ^ (1 / 8 : ℝ) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_mul hn0.le]
        unfold η
        rw [div_mul_eq_mul_div, ← Real.rpow_add hn0]
        have hexp : ((2 * m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) + (-(m : ℝ) - 3 / 8) = 1 / 8 := by
          push_cast; ring
        rw [hexp]
        ring
      rw [← hsimp]
      exact mul_le_mul_of_nonneg_right hsq (eta_pos hn).le
    refine tendsto_atTop_mono' atTop hlb ?_
    exact Tendsto.const_mul_atTop (by positivity)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop)
  -- Limit of scale * J
  have hJ_lim : Tendsto (fun n : ℕ => (n : ℝ) ^ ((m : ℝ) + 1 / 2) * J n)
      atTop (nhds (Real.sqrt (Real.pi * (2 * (m : ℝ) + 1) / 2))) := by
    have hprod := hpref.mul (tendsto_gaussian_Ioi.comp hupper)
    have hconst : Real.sqrt (2 * (2 * (m : ℝ) + 1)) * (Real.sqrt Real.pi / 2) =
        Real.sqrt (Real.pi * (2 * (m : ℝ) + 1) / 2) := by
      have h1 : Real.sqrt (2 * (2 * (m : ℝ) + 1)) * Real.sqrt Real.pi =
          Real.sqrt (2 * (2 * (m : ℝ) + 1) * Real.pi) := (Real.sqrt_mul (by positivity) _).symm
      rw [mul_div_assoc', h1, show (2 : ℝ) = Real.sqrt 4 by norm_num, ← Real.sqrt_div (by positivity)]
      congr 1; ring
    rw [hconst] at hprod
    exact hprod.congr' (hJ_eq.mono (fun _ h => h.symm))
  -- Squeeze I_main between exp(-n^(-1/2)) * J and J
  have hlow : ∀ᶠ n : ℕ in atTop,
      Real.exp (-((n : ℝ) ^ (-(1 / 2 : ℝ)))) * ((n : ℝ) ^ ((m : ℝ) + 1 / 2) * J n) ≤
        (n : ℝ) ^ ((m : ℝ) + 1 / 2) * ∫ u in (0 : ℝ)..(η m n), F m n u := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold J
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (eta_pos hn).le
    · exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2)))).intervalIntegrable _ _
    · exact (continuous_F m n).intervalIntegrable _ _
    · intro u hu
      exact exp_V_W_le_F hn hu.1 hu.2
  have hup : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((m : ℝ) + 1 / 2) * ∫ u in (0 : ℝ)..(η m n), F m n u ≤
        (n : ℝ) ^ ((m : ℝ) + 1 / 2) * J n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold J
    apply intervalIntegral.integral_mono_on (eta_pos hn).le
    · exact (continuous_F m n).intervalIntegrable _ _
    · exact (Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2))).intervalIntegrable _ _
    · intro u hu
      exact F_le_exp_V hn hu.1 hu.2
  have hexp1 : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) ^ (-(1 / 2 : ℝ))))) atTop (nhds 1) := by
    have h0 : Tendsto (fun n : ℕ => -((n : ℝ) ^ (-(1 / 2 : ℝ)))) atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).neg
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hexp1.mul hJ_lim) hJ_lim hlow hup

/-! ### Section 4: Distance to ℤ, finite differences, and tail bound -/

private noncomputable def distZ (y : ℝ) : ℝ := |y - (round y : ℝ)|

private lemma distZ_nonneg (y : ℝ) : 0 ≤ distZ y := abs_nonneg _

private lemma distZ_le_half (y : ℝ) : distZ y ≤ 1 / 2 := abs_sub_round y

private lemma distZ_le_abs_sub_int (y : ℝ) (z : ℤ) : distZ y ≤ |y - (z : ℝ)| := by
  unfold distZ
  set k : ℤ := round y
  by_cases hzk : z = k
  · rw [hzk]
  · have hhalf : |y - (k : ℝ)| ≤ 1 / 2 := abs_sub_round y
    have hdiff : (1 : ℝ) ≤ |(k : ℝ) - (z : ℝ)| := by
      have hne : k - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hzk)
      have habs : (1 : ℤ) ≤ |k - z| := Int.one_le_abs hne
      have : ((1 : ℤ) : ℝ) ≤ ((|k - z| : ℤ) : ℝ) := Int.cast_le.mpr habs
      simpa [Int.cast_abs] using this
    have htri : |(k : ℝ) - (z : ℝ)| ≤ |y - (k : ℝ)| + |y - (z : ℝ)| := by
      have heq : (k : ℝ) - (z : ℝ) = -(y - (k : ℝ)) + (y - (z : ℝ)) := by ring
      rw [heq]
      calc |-(y - (k : ℝ)) + (y - (z : ℝ))|
          ≤ |-(y - (k : ℝ))| + |y - (z : ℝ)| := abs_add_le _ _
        _ = |y - (k : ℝ)| + |y - (z : ℝ)| := by rw [abs_neg]
    linarith

private lemma distZ_eq_abs_of_le_half {y : ℝ} (hy : |y| ≤ 1 / 2) : distZ y = |y| := by
  apply le_antisymm
  · simpa using distZ_le_abs_sub_int y 0
  · unfold distZ
    set k : ℤ := round y
    rcases lt_trichotomy k 0 with hk | hk | hk
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
      have hy' : -1 / 2 ≤ y := by linarith [neg_abs_le y]
      have : |y - (k : ℝ)| = y - (k : ℝ) := abs_of_nonneg (by linarith)
      rw [this]
      linarith [abs_le.mp hy]
    · simp [hk]
    · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hy' : y ≤ 1 / 2 := by linarith [le_abs_self y]
      have : |y - (k : ℝ)| = (k : ℝ) - y := by
        rw [abs_of_nonpos (by linarith)]; ring
      rw [this]
      linarith [abs_le.mp hy]

private lemma distZ_add_int (y : ℝ) (z : ℤ) : distZ (y + (z : ℝ)) = distZ y := by
  apply le_antisymm
  · calc distZ (y + (z : ℝ)) ≤ |(y + (z : ℝ)) - ((round y + z : ℤ) : ℝ)| :=
          distZ_le_abs_sub_int _ _
      _ = |y - (round y : ℝ)| := by push_cast; ring_nf
      _ = distZ y := rfl
  · calc distZ y ≤ |y - ((round (y + (z : ℝ)) - z : ℤ) : ℝ)| :=
          distZ_le_abs_sub_int _ _
      _ = |(y + (z : ℝ)) - (round (y + (z : ℝ)) : ℝ)| := by push_cast; ring_nf
      _ = distZ (y + (z : ℝ)) := rfl

private lemma distZ_add_le (x y : ℝ) : distZ (x + y) ≤ distZ x + distZ y := by
  calc distZ (x + y) ≤ |(x + y) - ((round x + round y : ℤ) : ℝ)| := distZ_le_abs_sub_int _ _
    _ = |(x - (round x : ℝ)) + (y - (round y : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := abs_add_le _ _
    _ = distZ x + distZ y := rfl

private lemma distZ_sub_le (x y : ℝ) : distZ x - distZ y ≤ distZ (x + y) := by
  have hneg : distZ (-y) = distZ y := by
    apply le_antisymm
    · calc distZ (-y) ≤ |-y - ((-round y : ℤ) : ℝ)| := distZ_le_abs_sub_int _ _
        _ = |-(y - (round y : ℝ))| := by push_cast; ring_nf
        _ = distZ y := by rw [abs_neg]; rfl
    · calc distZ y ≤ |y - ((-round (-y) : ℤ) : ℝ)| := distZ_le_abs_sub_int _ _
        _ = |-(-y - (round (-y) : ℝ))| := by push_cast; ring_nf
        _ = distZ (-y) := by rw [abs_neg]; rfl
  have h := distZ_add_le (x + y) (-y)
  rw [add_neg_cancel_right, hneg] at h
  linarith

private lemma distZ_int_mul_le (c : ℤ) (x : ℝ) : distZ ((c : ℝ) * x) ≤ |(c : ℝ)| * distZ x := by
  calc distZ ((c : ℝ) * x) ≤ |(c : ℝ) * x - ((c * round x : ℤ) : ℝ)| := distZ_le_abs_sub_int _ _
    _ = |(c : ℝ) * (x - (round x : ℝ))| := by push_cast; ring_nf
    _ = |(c : ℝ)| * |x - (round x : ℝ)| := abs_mul _ _
    _ = |(c : ℝ)| * distZ x := rfl

private lemma distZ_sum_int_mul_le {ι : Type*} (s : Finset ι) (c : ι → ℤ) (x : ι → ℝ) :
    distZ (∑ i ∈ s, (c i : ℝ) * x i) ≤ ∑ i ∈ s, |(c i : ℝ)| * distZ (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [distZ]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (distZ_add_le _ _) (add_le_add (distZ_int_mul_le _ _) ih)

private lemma abs_cos_pi_mul_le_exp_distZ (y : ℝ) :
    |Real.cos (Real.pi * y)| ≤ Real.exp (-(Real.pi ^ 2 / 2) * (distZ y) ^ 2) := by
  set k : ℤ := round y
  set t : ℝ := Real.pi * (y - (k : ℝ))
  have ht : |t| ≤ Real.pi / 2 := by
    simp only [t, abs_mul, abs_of_pos Real.pi_pos]
    have hhalf : |y - (k : ℝ)| ≤ 1 / 2 := abs_sub_round y
    nlinarith [Real.pi_pos]
  have hcos : |Real.cos (Real.pi * y)| = Real.cos |t| := by
    have hy : Real.pi * y = t + (k : ℝ) * Real.pi := by simp [t]; ring
    rw [hy, Real.cos_add_int_mul_pi, abs_mul]
    have hpow : |(-1 : ℝ) ^ k| = 1 := by
      rcases Int.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · have : k = 2 * r := by omega
        rw [this, zpow_mul]; norm_num
      · rw [hr, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]; norm_num
    rw [hpow, one_mul, ← Real.cos_abs]
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg t, Real.pi_pos], ht⟩)
  rw [hcos]
  have hle := cos_le_exp_neg_sq_div_two (abs_nonneg t) ht
  convert hle using 2
  rw [sq_abs]
  simp only [t, distZ, sq_abs]
  ring

/-! #### Finite difference identity -/

private def fwdDiff (h : ℤ) (f : ℤ → ℤ) (x : ℤ) : ℤ := f (x + h) - f x

private lemma fwdDiff_iter_eq (h : ℤ) :
    ∀ (r : ℕ) (f : ℤ → ℤ) (x : ℤ),
      (fwdDiff h)^[r] f x =
        ∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - j) * (r.choose j : ℤ) * f (x + j * h) := by
  intro r
  induction r with
  | zero =>
    intro f x
    simp
  | succ r ih =>
    intro f x
    rw [Function.iterate_succ_apply', fwdDiff, ih f (x + h), ih f x]
    have h1 : ∑ j ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (r - j) * (r.choose j : ℤ) * f (x + h + j * h) =
        ∑ j ∈ Finset.Ico 1 (r + 2),
          (-1 : ℤ) ^ (r + 1 - j) * (r.choose (j - 1) : ℤ) * f (x + j * h) := by
      rw [Finset.sum_Ico_eq_sum_range]
      rw [show r + 2 - 1 = r + 1 by omega]
      apply Finset.sum_congr rfl
      intro j _
      have hexp : r + 1 - (1 + j) = r - j := by omega
      have hsub : 1 + j - 1 = j := by omega
      rw [hexp, hsub]
      congr 2
      push_cast; ring
    have h2 : ∑ j ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (r - j) * (r.choose j : ℤ) * f (x + j * h) =
        (-1 : ℤ) ^ r * f x +
        ∑ j ∈ Finset.Ico 1 (r + 1),
          (-1 : ℤ) ^ (r - j) * (r.choose j : ℤ) * f (x + j * h) := by
      rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < r + 1)]
      simp
    have h1' : ∑ j ∈ Finset.Ico 1 (r + 2),
        (-1 : ℤ) ^ (r + 1 - j) * (r.choose (j - 1) : ℤ) * f (x + j * h) =
        (∑ j ∈ Finset.Ico 1 (r + 1),
          (-1 : ℤ) ^ (r + 1 - j) * (r.choose (j - 1) : ℤ) * f (x + j * h)) +
        f (x + (r + 1 : ℕ) * h) := by
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1)]
      simp
    rw [h1, h1', h2]
    have hrhs : ∑ j ∈ Finset.range (r + 2),
        (-1 : ℤ) ^ (r + 1 - j) * ((r + 1).choose j : ℤ) * f (x + j * h) =
        (-1 : ℤ) ^ (r + 1) * f x +
        (∑ j ∈ Finset.Ico 1 (r + 1),
          (-1 : ℤ) ^ (r + 1 - j) * ((r + 1).choose j : ℤ) * f (x + j * h)) +
        f (x + (r + 1 : ℕ) * h) := by
      rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ (by omega : 0 < r + 1)]
      simp
    rw [hrhs]
    have hmid : (∑ j ∈ Finset.Ico 1 (r + 1),
          (-1 : ℤ) ^ (r + 1 - j) * (r.choose (j - 1) : ℤ) * f (x + j * h)) -
        (∑ j ∈ Finset.Ico 1 (r + 1),
          (-1 : ℤ) ^ (r - j) * (r.choose j : ℤ) * f (x + j * h)) =
        ∑ j ∈ Finset.Ico 1 (r + 1),
          (-1 : ℤ) ^ (r + 1 - j) * ((r + 1).choose j : ℤ) * f (x + j * h) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hj1 : j = (j - 1) + 1 := by omega
      have hch : (r + 1).choose j = r.choose (j - 1) + r.choose j := by
        conv_lhs => rw [hj1]
        rw [Nat.choose_succ_succ]
        congr 1; congr 1; omega
      have hexp : r + 1 - j = (r - j) + 1 := by omega
      rw [hch, hexp, pow_succ]
      push_cast
      ring
    have hpow0 : (-1 : ℤ) ^ (r + 1) = -((-1 : ℤ) ^ r) := by rw [pow_succ]; ring
    rw [hpow0]
    linarith

private lemma fwdDiff_add (h : ℤ) (f g : ℤ → ℤ) :
    fwdDiff h (fun x => f x + g x) = fun x => fwdDiff h f x + fwdDiff h g x := by
  ext x; simp [fwdDiff]; ring

private lemma fwdDiff_const_mul (h c : ℤ) (f : ℤ → ℤ) :
    fwdDiff h (fun x => c * f x) = fun x => c * fwdDiff h f x := by
  ext x; simp [fwdDiff]; ring

private lemma fwdDiff_iter_add (h : ℤ) (r : ℕ) (f g : ℤ → ℤ) :
    (fwdDiff h)^[r] (fun x => f x + g x) = fun x => (fwdDiff h)^[r] f x + (fwdDiff h)^[r] g x := by
  induction r generalizing f g with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      fwdDiff_add, ih]

private lemma fwdDiff_iter_const_mul (h c : ℤ) (r : ℕ) (f : ℤ → ℤ) :
    (fwdDiff h)^[r] (fun x => c * f x) = fun x => c * (fwdDiff h)^[r] f x := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, fwdDiff_const_mul, ih]

private lemma fwdDiff_iter_sum {ι : Type*} (h : ℤ) (r : ℕ) (s : Finset ι) (f : ι → ℤ → ℤ) (x : ℤ) :
    (fwdDiff h)^[r] (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, (fwdDiff h)^[r] (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hzero : ∀ k : ℕ, (fwdDiff h)^[k] (fun _ : ℤ => (0 : ℤ)) = fun _ => 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply', ihk]
        ext y; simp [fwdDiff]
    rw [hzero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [fwdDiff_iter_add]
    dsimp only
    rw [ih]

private lemma fwdDiff_pow_of_lt (h : ℤ) :
    ∀ (d r : ℕ), d < r → (fwdDiff h)^[r] (fun x : ℤ => x ^ d) = fun _ => 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero =>
      intro r hr
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      rw [Function.iterate_succ_apply]
      have h1 : fwdDiff h (fun x : ℤ => x ^ 0) = fun _ => 0 := by ext x; simp [fwdDiff]
      rw [h1]
      have hzero : ∀ k : ℕ, (fwdDiff h)^[k] (fun _ : ℤ => (0 : ℤ)) = fun _ => 0 := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply', ihk]; ext y; simp [fwdDiff]
      exact hzero r'
    | succ d =>
      intro r hr
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      rw [Function.iterate_succ_apply]
      have hbin : fwdDiff h (fun x : ℤ => x ^ (d + 1)) =
          fun x => ∑ i ∈ Finset.range (d + 1), (((d + 1).choose i : ℤ) * h ^ (d + 1 - i)) * x ^ i := by
        ext x
        simp only [fwdDiff]
        rw [add_pow, Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, add_sub_cancel_right]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hbin]
      ext x
      rw [fwdDiff_iter_sum]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [fwdDiff_iter_const_mul, ih i (by omega) r' (by omega)]
      simp

private lemma fwdDiff_pow_eq_factorial (h : ℤ) :
    ∀ (m : ℕ), (fwdDiff h)^[m] (fun x : ℤ => x ^ m) = fun _ => (m.factorial : ℤ) * h ^ m := by
  intro m
  induction m with
  | zero =>
    ext x; simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hbin : fwdDiff h (fun x : ℤ => x ^ (m + 1)) =
        fun x => ((m + 1 : ℤ) * h) * x ^ m +
          ∑ i ∈ Finset.range m, (((m + 1).choose i : ℤ) * h ^ (m + 1 - i)) * x ^ i := by
      ext x
      simp only [fwdDiff]
      rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
        add_sub_cancel_right, Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one]
      rw [add_comm]
      congr 1
      · push_cast; ring
      · apply Finset.sum_congr rfl
        intro i _; ring
    rw [hbin, fwdDiff_iter_add, fwdDiff_iter_const_mul, ih]
    ext x
    rw [fwdDiff_iter_sum]
    have hzero : ∑ i ∈ Finset.range m,
        (fwdDiff h)^[m] (fun y : ℤ => ((m + 1).choose i : ℤ) * h ^ (m + 1 - i) * y ^ i) x = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [fwdDiff_iter_const_mul, fwdDiff_pow_of_lt h i m hi]
      simp
    rw [hzero, add_zero, Nat.factorial_succ]
    push_cast
    ring

private lemma sum_choose_pow_eq_factorial (m k h : ℕ) :
    ∑ j ∈ Finset.range (m + 1),
      ((-1 : ℤ) ^ (m - j) * (m.choose j : ℤ) : ℝ) * (((k + j * h) ^ m : ℕ) : ℝ) =
      (m.factorial : ℝ) * (h : ℝ) ^ m := by
  have hint := congr_fun (fwdDiff_pow_eq_factorial (h : ℤ) m) (k : ℤ)
  rw [fwdDiff_iter_eq] at hint
  have hcast : (∑ j ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ (m - j) * (m.choose j : ℤ) * ((k : ℤ) + (j : ℤ) * (h : ℤ)) ^ m : ℤ) =
      (m.factorial : ℤ) * (h : ℤ) ^ m := hint
  have hr := congr_arg (Int.cast (R := ℝ)) hcast
  push_cast at hr
  simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_mul] using hr

private lemma block_single_lower_bound (m k h : ℕ) (v : ℝ) :
    (distZ ((m.factorial : ℝ) * (h : ℝ) ^ m * v)) ^ 2 / (4 : ℝ) ^ m ≤
      ∑ j ∈ Finset.range (m + 1), (distZ ((((k + j * h) ^ m : ℕ) : ℝ) * v)) ^ 2 := by
  have hid : (m.factorial : ℝ) * (h : ℝ) ^ m * v =
      ∑ j ∈ Finset.range (m + 1),
        (((-1 : ℤ) ^ (m - j) * (m.choose j : ℤ) : ℤ) : ℝ) * ((((k + j * h) ^ m : ℕ) : ℝ) * v) := by
    rw [← sum_choose_pow_eq_factorial m k h, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    push_cast; ring
  have htri : distZ ((m.factorial : ℝ) * (h : ℝ) ^ m * v) ≤
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * distZ ((((k + j * h) ^ m : ℕ) : ℝ) * v) := by
    rw [hid]
    refine le_trans (distZ_sum_int_mul_le _ _ _) (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (m + 1))
    (fun j => (m.choose j : ℝ)) (fun j => distZ ((((k + j * h) ^ m : ℕ) : ℝ) * v))
  have hch_sq : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) ^ 2 ≤ (4 : ℝ) ^ m := by
    have hsum : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) = (2 : ℝ) ^ m := by
      exact_mod_cast Nat.sum_range_choose m
    calc ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) ^ 2
        ≤ (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ)) ^ 2 := by
          exact Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => Nat.cast_nonneg _)
      _ = ((2 : ℝ) ^ m) ^ 2 := by rw [hsum]
      _ = (4 : ℝ) ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hsq : (distZ ((m.factorial : ℝ) * (h : ℝ) ^ m * v)) ^ 2 ≤
      (4 : ℝ) ^ m * ∑ j ∈ Finset.range (m + 1), (distZ ((((k + j * h) ^ m : ℕ) : ℝ) * v)) ^ 2 := by
    calc (distZ ((m.factorial : ℝ) * (h : ℝ) ^ m * v)) ^ 2
        ≤ (∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * distZ ((((k + j * h) ^ m : ℕ) : ℝ) * v)) ^ 2 :=
          pow_le_pow_left₀ (distZ_nonneg _) htri 2
      _ ≤ (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) ^ 2) *
            (∑ j ∈ Finset.range (m + 1), (distZ ((((k + j * h) ^ m : ℕ) : ℝ) * v)) ^ 2) := hcs
      _ ≤ (4 : ℝ) ^ m *
            (∑ j ∈ Finset.range (m + 1), (distZ ((((k + j * h) ^ m : ℕ) : ℝ) * v)) ^ 2) :=
          mul_le_mul_of_nonneg_right hch_sq (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma block_lower_bound {m n h : ℕ} (hh : 1 ≤ h) (hn : 2 * (m + 1) * h ≤ n) (v : ℝ) :
    (n : ℝ) / (2 * ((m : ℝ) + 1) * (4 : ℝ) ^ m) *
        (distZ ((m.factorial : ℝ) * (h : ℝ) ^ m * v)) ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 n, (distZ (((k ^ m : ℕ) : ℝ) * v)) ^ 2 := by
  set q := n / ((m + 1) * h)
  have hq : 1 ≤ q := Nat.div_pos (by nlinarith) (by positivity)
  set idx := (Finset.range q ×ˢ Finset.range h) ×ˢ Finset.range (m + 1)
  let φ : (ℕ × ℕ) × ℕ → ℕ := fun p => 1 + p.1.2 + (p.1.1 * (m + 1) + p.2) * h
  have hinj : Set.InjOn φ idx := by
    intro ⟨⟨b₁, r₁⟩, j₁⟩ h₁ ⟨⟨b₂, r₂⟩, j₂⟩ h₂ heq
    simp only [idx, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h₁ h₂
    simp only [φ] at heq
    have hr : r₁ = r₂ := by
      have hmod := congr_arg (· % h) (show r₁ + (b₁ * (m + 1) + j₁) * h =
        r₂ + (b₂ * (m + 1) + j₂) * h by omega)
      simp only [Nat.add_mul_mod_self_right] at hmod
      rwa [Nat.mod_eq_of_lt h₁.1.2, Nat.mod_eq_of_lt h₂.1.2] at hmod
    subst hr
    have hmul : b₁ * (m + 1) + j₁ = b₂ * (m + 1) + j₂ := by
      have : (b₁ * (m + 1) + j₁) * h = (b₂ * (m + 1) + j₂) * h := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    have hj : j₁ = j₂ := by
      have hmod := congr_arg (· % (m + 1)) hmul
      simp only [Nat.mul_add_mod_self_right] at hmod
      rwa [Nat.mod_eq_of_lt h₁.2, Nat.mod_eq_of_lt h₂.2] at hmod
    subst hj
    have hb : b₁ = b₂ := by
      have : b₁ * (m + 1) = b₂ * (m + 1) := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    subst hb
    rfl
  have hmem : ∀ p ∈ idx, φ p ∈ Finset.Icc 1 n := by
    intro ⟨⟨b, r⟩, j⟩ hp
    simp only [idx, Finset.mem_product, Finset.mem_range] at hp
    rw [Finset.mem_Icc]
    refine ⟨by simp [φ]; omega, ?_⟩
    simp only [φ]
    have h1 : b * (m + 1) + j + 1 ≤ q * (m + 1) := by
      have : b + 1 ≤ q := hp.1.1
      have : j + 1 ≤ m + 1 := hp.2
      nlinarith
    have h2 : 1 + r + (b * (m + 1) + j) * h ≤ q * ((m + 1) * h) := by
      have : r + 1 ≤ h := hp.1.2
      nlinarith
    exact le_trans h2 (Nat.div_mul_le_self n ((m + 1) * h))
  have hsum_le : ∑ p ∈ idx, (distZ ((((φ p) ^ m : ℕ) : ℝ) * v)) ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 n, (distZ (((k ^ m : ℕ) : ℝ) * v)) ^ 2 := by
    rw [← Finset.sum_image (f := fun k => (distZ (((k ^ m : ℕ) : ℝ) * v)) ^ 2) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => by
        rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
        exact hmem p hp)
      (fun _ _ _ => sq_nonneg _)
  refine le_trans ?_ hsum_le
  rw [Finset.sum_product]
  have hinner : ∀ br ∈ Finset.range q ×ˢ Finset.range h,
      (distZ ((m.factorial : ℝ) * (h : ℝ) ^ m * v)) ^ 2 / (4 : ℝ) ^ m ≤
        ∑ j ∈ Finset.range (m + 1), (distZ ((((φ (br, j)) ^ m : ℕ) : ℝ) * v)) ^ 2 := by
    intro ⟨b, r⟩ _
    have hbl := block_single_lower_bound m (1 + r + b * (m + 1) * h) h v
    refine le_trans hbl (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro j _
    have hidx : 1 + r + b * (m + 1) * h + j * h = φ ((b, r), j) := by
      simp only [φ]; ring
    rw [hidx]
  have hsum_blocks := Finset.sum_le_sum hinner
  rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range, nsmul_eq_mul] at hsum_blocks
  refine le_trans ?_ hsum_blocks
  have hqh : (n : ℝ) / (2 * ((m : ℝ) + 1)) ≤ ((q * h : ℕ) : ℝ) := by
    have hnat : n ≤ 2 * (q * ((m + 1) * h)) := by
      have hdiv : n < q * ((m + 1) * h) + (m + 1) * h :=
        Nat.lt_div_mul_add (a := n) (b := (m + 1) * h) (by positivity)
      have hle : (m + 1) * h ≤ q * ((m + 1) * h) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hr : (n : ℝ) ≤ 2 * ((q * h : ℕ) : ℝ) * ((m : ℝ) + 1) := by
      have : (n : ℝ) ≤ (2 * (q * ((m + 1) * h)) : ℕ) := Nat.cast_le.mpr hnat
      push_cast at this ⊢
      linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  calc (n : ℝ) / (2 * ((m : ℝ) + 1) * (4 : ℝ) ^ m) *
        (distZ ((m.factorial : ℝ) * (h : ℝ) ^ m * v)) ^ 2
      = ((n : ℝ) / (2 * ((m : ℝ) + 1))) *
          ((distZ ((m.factorial : ℝ) * (h : ℝ) ^ m * v)) ^ 2 / (4 : ℝ) ^ m) := by
            have hne1 : (2 * ((m : ℝ) + 1)) ≠ 0 := by positivity
            have hne2 : (4 : ℝ) ^ m ≠ 0 := by positivity
            field_simp [hne1, hne2]
    _ ≤ ((q * h : ℕ) : ℝ) *
          ((distZ ((m.factorial : ℝ) * (h : ℝ) ^ m * v)) ^ 2 / (4 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_right hqh (by positivity)

private lemma sum_distZ_sq_lower_bound {m : ℕ} (hm : 1 ≤ m) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ v ∈ Set.Icc (η m n / Real.pi) (1 / 2),
      c * (n : ℝ) ^ (1 / 4 : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 n, (distZ (((k ^ m : ℕ) : ℝ) * v)) ^ 2 := by
  set D : ℝ := ((2 * ((m : ℝ) + 1)) ^ m) / 2
  have hDpos : 0 < D := by positivity
  -- Pick positive constants for all 4 cases
  set c1 : ℝ := 1 / (2 * ((m : ℝ) + 1) * (4 : ℝ) ^ m)
  set c2 : ℝ := 1 / (2 * ((m : ℝ) + 1) * (4 : ℝ) ^ m) * (1 / (2 : ℝ) ^ (m + 1)) ^ 2
  set c3 : ℝ := (1 / (16 * ((m : ℝ) + 1))) * (1 / ((16 * ((m : ℝ) + 1)) ^ m * Real.pi)) ^ 2
  set c4 : ℝ := (1 / (8 * ((m : ℝ) + 1) * (m.factorial : ℝ))) * (1 / (2 * (m.factorial : ℝ))) ^ 2
  set c : ℝ := min (min c1 c2) (min c3 c4)
  have hcpos : 0 < c := by
    have hmf : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have : 0 < c1 := by positivity
    have : 0 < c2 := by positivity
    have : 0 < c3 := by positivity
    have : 0 < c4 := by positivity
    exact lt_min (lt_min ‹0 < c1› ‹0 < c2›) (lt_min ‹0 < c3› ‹0 < c4›)
  -- Pick N₀ sufficiently large for all 4 cases
  set N₀ : ℕ := max (max 64 (16 * (m + 1) * m.factorial))
    (Nat.ceil (4 * D) + 16 * (m + 1))
  refine ⟨c, hcpos, N₀, ?_⟩
  intro n hn v hv
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hn64 : 64 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnm : 16 * (m + 1) * m.factorial ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnD : Nat.ceil (4 * D) ≤ n := by
    have : Nat.ceil (4 * D) + 16 * (m + 1) ≤ n := le_trans (le_max_right _ _) hn
    omega
  have hn_ge_pow : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    calc (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  set a : ℤ := round ((m.factorial : ℝ) * v)
  set r : ℝ := (m.factorial : ℝ) * v - (a : ℝ)
  have hr_abs : |r| = distZ ((m.factorial : ℝ) * v) := rfl
  -- Case 1: |r| ≥ n^(-1/3)
  by_cases hcase1 : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ |r|
  · have hbl := block_lower_bound (m := m) (n := n) (h := 1) le_rfl
      (by
        have hmf1 : 1 ≤ m.factorial := Nat.factorial_pos m
        nlinarith) v
    simp only [Nat.cast_one, one_pow, mul_one] at hbl
    refine le_trans ?_ hbl
    have h1 : c ≤ c1 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hpow : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) * ((n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 := by
      have heq : (n : ℝ) * ((n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 = (n : ℝ) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
        nth_rw 1 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn0]
        congr 1; norm_num
      rw [heq]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
    calc c * (n : ℝ) ^ (1 / 4 : ℝ)
        ≤ c1 * (n : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ c1 * ((n : ℝ) * ((n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ c1 * ((n : ℝ) * (distZ ((m.factorial : ℝ) * v)) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ hn0.le
          rw [← hr_abs]
          exact pow_le_pow_left₀ (by positivity) hcase1 2
      _ = (n : ℝ) / (2 * ((m : ℝ) + 1) * (4 : ℝ) ^ m) * (distZ ((m.factorial : ℝ) * v)) ^ 2 := by
          simp only [c1]; ring
  push Not at hcase1
  -- Case 2: D / n^m ≤ |r| < n^(-1/3)
  by_cases hcase2 : D / (n : ℝ) ^ m ≤ |r|
  · have hr_lt_half : |r| < 1 / 2 := by
      have h64 : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / 4 := by
        have h1 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn64
        calc (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (64 : ℝ) ^ (-(1 / 3 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) h1 (by norm_num)
          _ = ((4 : ℝ) ^ (3 : ℝ)) ^ (-(1 / 3 : ℝ)) := by norm_num
          _ = (4 : ℝ) ^ ((3 : ℝ) * -(1 / 3 : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
          _ = 1 / 4 := by norm_num
      linarith
    have hr_pos : 0 < |r| := lt_of_lt_of_le (by positivity) hcase2
    have hinv_gt1 : 1 < 1 / (2 * |r|) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    set x : ℝ := (1 / (2 * |r|)) ^ (1 / (m : ℝ))
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hx_gt1 : 1 < x := Real.one_lt_rpow hinv_gt1 (by positivity)
    set h : ℕ := Nat.floor x
    have hh1 : 1 ≤ h := by
      exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx_gt1.le).ne'
    have hh_le_x : (h : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_lt_2h : x < 2 * (h : ℝ) := by
      have h1 : x < (h : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
      linarith
    have hxm : x ^ m = 1 / (2 * |r|) := by
      simp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hmpos.ne',
        Real.rpow_one]
    have hx_le_bound : x ≤ (n : ℝ) / (2 * ((m : ℝ) + 1)) := by
      have h1 : 1 / (2 * |r|) ≤ ((n : ℝ) / (2 * ((m : ℝ) + 1))) ^ m := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have h2 : D ≤ |r| * (n : ℝ) ^ m := (div_le_iff₀ (by positivity)).mp hcase2
        simp only [D] at h2
        linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hmpos.ne',
        Real.rpow_one] at h2
      exact h2
    have h2mh_le_n : 2 * (m + 1) * h ≤ n := by
      have hr' : (2 * ((m : ℝ) + 1)) * (h : ℝ) ≤ (n : ℝ) := by
        have := le_trans hh_le_x hx_le_bound
        rwa [le_div_iff₀ (by positivity), mul_comm] at this
      exact_mod_cast hr'
    have hhmr_le : (h : ℝ) ^ m * |r| ≤ 1 / 2 := by
      have h1 : (h : ℝ) ^ m ≤ 1 / (2 * |r|) := by
        rw [← hxm]
        exact pow_le_pow_left₀ (Nat.cast_nonneg h) hh_le_x m
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    have hhmr_gt : 1 / (2 : ℝ) ^ (m + 1) < (h : ℝ) ^ m * |r| := by
      have h1 : 1 / (2 * |r|) < (2 * (h : ℝ)) ^ m := by
        rw [← hxm]
        exact pow_lt_pow_left₀ hx_lt_2h (by linarith) (by omega)
      rw [mul_pow, div_lt_iff₀ (by positivity)] at h1
      rw [div_lt_iff₀ (by positivity), pow_succ]
      linarith
    have hdist_h : 1 / (2 : ℝ) ^ (m + 1) ≤ distZ ((m.factorial : ℝ) * (h : ℝ) ^ m * v) := by
      have heq : (m.factorial : ℝ) * (h : ℝ) ^ m * v =
          (h : ℝ) ^ m * r + (((h ^ m : ℕ) * a : ℤ) : ℝ) := by
        simp only [r]
        push_cast; ring
      rw [heq, distZ_add_int]
      have habs : |(h : ℝ) ^ m * r| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact hhmr_le
      rw [distZ_eq_abs_of_le_half habs, abs_mul, abs_of_nonneg (by positivity)]
      exact hhmr_gt.le
    have hbl := block_lower_bound hh1 h2mh_le_n v
    refine le_trans ?_ hbl
    have hc_le : c ≤ c2 := le_trans (min_le_left _ _) (min_le_right _ _)
    calc c * (n : ℝ) ^ (1 / 4 : ℝ)
        ≤ c2 * (n : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hc_le (by positivity)
      _ ≤ c2 * (n : ℝ) := mul_le_mul_of_nonneg_left hn_ge_pow (by positivity)
      _ = (n : ℝ) / (2 * ((m : ℝ) + 1) * (4 : ℝ) ^ m) * (1 / (2 : ℝ) ^ (m + 1)) ^ 2 := by
          simp only [c2]; ring
      _ ≤ (n : ℝ) / (2 * ((m : ℝ) + 1) * (4 : ℝ) ^ m) *
            (distZ ((m.factorial : ℝ) * (h : ℝ) ^ m * v)) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ (by positivity) hdist_h 2
  push Not at hcase2
  -- Now |r| < D / n^m. Also D / n^m < 1/4 since n ≥ ceil(4*D) and m ≥ 1
  have hr_lt_quarter : |r| < 1 / 4 := by
    have h1 : 4 * D ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hnD)
    have h2 : (n : ℝ) ≤ (n : ℝ) ^ m := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ m := pow_le_pow_right₀ this hm
    have h3 : D / (n : ℝ) ^ m ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  -- Split on a = 0 vs a ≠ 0
  by_cases ha0 : a = 0
  · -- Case 3: a = 0, so v = r / m! ∈ [η/π, D / (m! * n^m)]
    have hv_eq : v = r / (m.factorial : ℝ) := by
      simp only [r, ha0, Int.cast_zero, sub_zero]
      have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hmf]
    have hv_pos : 0 < v := lt_of_lt_of_le (div_pos (eta_pos hn1) Real.pi_pos) hv.1
    have hr_pos : 0 < r := by
      rw [hv_eq] at hv_pos
      exact (div_pos_iff_of_pos_right (by positivity)).mp hv_pos
    have hv_le : v ≤ D / ((m.factorial : ℝ) * (n : ℝ) ^ m) := by
      rw [abs_of_pos hr_pos] at hcase2
      rw [hv_eq, mul_comm (m.factorial : ℝ), ← div_div]
      exact div_le_div_of_nonneg_right hcase2.le (by positivity)
    set L : ℕ := n / (8 * (m + 1))
    set U : ℕ := n / (4 * (m + 1))
    have hL1 : 1 ≤ L := by
      apply Nat.div_pos
      · have hmf1 : 1 ≤ m.factorial := Nat.factorial_pos m
        nlinarith
      · positivity
    have hLU : L ≤ U := Nat.div_le_div_left (by omega) (by positivity)
    have hUn : U ≤ n := Nat.div_le_self n _
    have hsub : Finset.Icc L U ⊆ Finset.Icc 1 n := by
      intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      exact ⟨le_trans hL1 hk.1, le_trans hk.2 hUn⟩
    have hsum_ge : ∑ k ∈ Finset.Icc L U, (distZ (((k ^ m : ℕ) : ℝ) * v)) ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 n, (distZ (((k ^ m : ℕ) : ℝ) * v)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    refine le_trans ?_ hsum_ge
    have hterm : ∀ k ∈ Finset.Icc L U,
        (1 / ((16 * ((m : ℝ) + 1)) ^ m * Real.pi) * (n : ℝ) ^ (-(3 / 8 : ℝ))) ^ 2 ≤
          (distZ (((k ^ m : ℕ) : ℝ) * v)) ^ 2 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_le : (k : ℝ) ≤ (n : ℝ) / (4 * ((m : ℝ) + 1)) := by
        have h1 : k * (4 * (m + 1)) ≤ n := le_trans (Nat.mul_le_mul_right _ hk.2)
          (Nat.div_mul_le_self n (4 * (m + 1)))
        have h2 : (k : ℝ) * (4 * ((m : ℝ) + 1)) ≤ (n : ℝ) := by exact_mod_cast h1
        rwa [le_div_iff₀ (by positivity)]
      have hkmv_le : ((k ^ m : ℕ) : ℝ) * v ≤ 1 / 2 := by
        rw [Nat.cast_pow]
        calc (k : ℝ) ^ m * v
            ≤ ((n : ℝ) / (4 * ((m : ℝ) + 1))) ^ m * (D / ((m.factorial : ℝ) * (n : ℝ) ^ m)) :=
              mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le m) hv_le hv_pos.le (by positivity)
          _ = (1 / (2 : ℝ) ^ (m + 1)) / (m.factorial : ℝ) := by
              simp only [D, div_pow, mul_pow]
              have hn_ne : (n : ℝ) ^ m ≠ 0 := by positivity
              have hm_ne : ((m : ℝ) + 1) ^ m ≠ 0 := by positivity
              have hmf_ne : (m.factorial : ℝ) ≠ 0 := by positivity
              have h2_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
              have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
                rw [← mul_pow]; norm_num
              rw [h4, pow_succ]
              field_simp [hn_ne, hm_ne, hmf_ne, h2_ne]
          _ ≤ (1 / 2) / 1 := by
              apply div_le_div₀ (by positivity)
              · rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
                linarith
              · norm_num
              · exact_mod_cast Nat.factorial_pos m
          _ = 1 / 2 := by norm_num
      have hdist_eq : distZ (((k ^ m : ℕ) : ℝ) * v) = ((k ^ m : ℕ) : ℝ) * v := by
        have hnn : 0 ≤ ((k ^ m : ℕ) : ℝ) * v := by positivity
        rw [distZ_eq_abs_of_le_half (by rw [abs_of_nonneg hnn]; exact hkmv_le), abs_of_nonneg hnn]
      rw [hdist_eq]
      apply pow_le_pow_left₀ (by positivity)
      have hk_ge : (n : ℝ) / (16 * ((m : ℝ) + 1)) ≤ (k : ℝ) := by
        have h1 : n < (L + 1) * (8 * (m + 1)) := by
          have hdiv : n < L * (8 * (m + 1)) + 8 * (m + 1) :=
            Nat.lt_div_mul_add (a := n) (b := 8 * (m + 1)) (by positivity)
          linarith
        have h3 : n ≤ L * (16 * (m + 1)) := by nlinarith
        have h4 : (n : ℝ) ≤ (k : ℝ) * (16 * ((m : ℝ) + 1)) := by
          have : n ≤ k * (16 * (m + 1)) := le_trans h3 (Nat.mul_le_mul_right _ hk.1)
          exact_mod_cast this
        rwa [div_le_iff₀ (by positivity)]
      calc 1 / ((16 * ((m : ℝ) + 1)) ^ m * Real.pi) * (n : ℝ) ^ (-(3 / 8 : ℝ))
          = ((n : ℝ) / (16 * ((m : ℝ) + 1))) ^ m * (η m n / Real.pi) := by
            rw [div_pow]
            unfold η
            have h1 : (n : ℝ) ^ m * (n : ℝ) ^ (-(m : ℝ) - 3 / 8) = (n : ℝ) ^ (-(3 / 8 : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_add hn0]
              congr 1; ring
            have hne1 : (16 * ((m : ℝ) + 1)) ^ m ≠ 0 := by positivity
            have hne2 : Real.pi ≠ 0 := Real.pi_ne_zero
            calc 1 / ((16 * ((m : ℝ) + 1)) ^ m * Real.pi) * (n : ℝ) ^ (-(3 / 8 : ℝ))
                = (n : ℝ) ^ (-(3 / 8 : ℝ)) / ((16 * ((m : ℝ) + 1)) ^ m * Real.pi) := by ring
              _ = ((n : ℝ) ^ m * (n : ℝ) ^ (-(m : ℝ) - 3 / 8)) /
                    ((16 * ((m : ℝ) + 1)) ^ m * Real.pi) := by rw [h1]
              _ = (n : ℝ) ^ m / (16 * ((m : ℝ) + 1)) ^ m *
                    ((n : ℝ) ^ (-(m : ℝ) - 3 / 8) / Real.pi) := by field_simp [hne1, hne2]
        _ ≤ ((k ^ m : ℕ) : ℝ) * v := by
            rw [Nat.cast_pow]
            exact mul_le_mul (pow_le_pow_left₀ (by positivity) hk_ge m) hv.1
              (div_pos (eta_pos hn1) Real.pi_pos).le (by positivity)
    have hsum_lb := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum_lb
    refine le_trans ?_ hsum_lb
    have hcard : (n : ℝ) / (16 * ((m : ℝ) + 1)) ≤ ((U + 1 - L : ℕ) : ℝ) := by
      have h1 : U ≥ 2 * L := by
        have hdiv1 : 2 * (n / (8 * (m + 1))) * (4 * (m + 1)) ≤ n := by
          calc 2 * (n / (8 * (m + 1))) * (4 * (m + 1))
              = (n / (8 * (m + 1))) * (8 * (m + 1)) := by ring
            _ ≤ n := Nat.div_mul_le_self n _
        exact (Nat.le_div_iff_mul_le (by positivity)).mpr hdiv1
      have h2 : L ≤ U + 1 - L := by omega
      have h3 : n ≤ 16 * (m + 1) * L := by
        have hdiv : n < L * (8 * (m + 1)) + 8 * (m + 1) :=
          Nat.lt_div_mul_add (a := n) (b := 8 * (m + 1)) (by positivity)
        nlinarith
      have h4 : (n : ℝ) ≤ ((U + 1 - L : ℕ) : ℝ) * (16 * ((m : ℝ) + 1)) := by
        have : n ≤ (U + 1 - L) * (16 * (m + 1)) := by nlinarith
        exact_mod_cast this
      rwa [div_le_iff₀ (by positivity)]
    have hc_le : c ≤ c3 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hpow : (n : ℝ) * ((n : ℝ) ^ (-(3 / 8 : ℝ))) ^ 2 = (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      nth_rw 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn0]
      congr 1; norm_num
    calc c * (n : ℝ) ^ (1 / 4 : ℝ)
        ≤ c3 * (n : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hc_le (by positivity)
      _ = ((n : ℝ) / (16 * ((m : ℝ) + 1))) *
            (1 / ((16 * ((m : ℝ) + 1)) ^ m * Real.pi) * (n : ℝ) ^ (-(3 / 8 : ℝ))) ^ 2 := by
          rw [mul_pow, ← hpow]
          simp only [c3]; ring
      _ ≤ ((U + 1 - L : ℕ) : ℝ) *
            (1 / ((16 * ((m : ℝ) + 1)) ^ m * Real.pi) * (n : ℝ) ^ (-(3 / 8 : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
  · -- Case 4: a ≠ 0 and |r| < D / n^m < 1/4
    have ha_pos : 1 ≤ a := by
      have hv_pos : 0 < v := lt_of_lt_of_le (div_pos (eta_pos hn1) Real.pi_pos) hv.1
      have h1 : -(1 / 4 : ℝ) < (a : ℝ) := by
        have : (a : ℝ) = (m.factorial : ℝ) * v - r := by simp [r]
        have : r < 1 / 4 := (abs_lt.mp hr_lt_quarter).2
        have : 0 < (m.factorial : ℝ) * v := by positivity
        linarith
      have ha_nn : 0 ≤ a := by
        by_contra h
        push Not at h
        have : (a : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        linarith
      omega
    have ha_le : (a : ℝ) ≤ (m.factorial : ℝ) / 2 := by
      have h1 : (a : ℝ) < (m.factorial : ℝ) / 2 + 1 / 4 := by
        have : (a : ℝ) = (m.factorial : ℝ) * v - r := by simp [r]
        have : -(1 / 4 : ℝ) < r := (abs_lt.mp hr_lt_quarter).1
        have : (m.factorial : ℝ) * v ≤ (m.factorial : ℝ) / 2 := by
          have := hv.2; nlinarith [Nat.factorial_pos m]
        linarith
      rcases eq_or_lt_of_le hm with rfl | hm2
      · simp at h1
        have : a ≤ 0 := by
          by_contra h; push Not at h
          have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
          linarith
        omega
      · have heven : 2 ∣ m.factorial := Nat.dvd_factorial (by norm_num) hm2
        obtain ⟨q, hq⟩ := heven
        have hq' : (m.factorial : ℝ) / 2 = (q : ℝ) := by
          have : (m.factorial : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hq
          linarith
        rw [hq'] at h1 ⊢
        have : a ≤ (q : ℤ) := by
          by_contra h; push Not at h
          have : ((q : ℤ) + 1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast Int.add_one_le_of_lt h
          push_cast at this; linarith
        exact_mod_cast this
    have hdist_a : 1 / (m.factorial : ℝ) ≤ distZ ((a : ℝ) / (m.factorial : ℝ)) := by
      have hpos : 0 < (a : ℝ) / (m.factorial : ℝ) := by
        have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
        positivity
      have hle : (a : ℝ) / (m.factorial : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      rw [distZ_eq_abs_of_le_half (by rw [abs_of_pos hpos]; exact hle), abs_of_pos hpos]
      apply div_le_div_of_nonneg_right (by exact_mod_cast ha_pos) (by positivity)
    set T := n / (4 * (m + 1) * m.factorial)
    have hT1 : 1 ≤ T := Nat.div_pos (by nlinarith) (by positivity)
    let ψ : ℕ → ℕ := fun t => 1 + t * m.factorial
    have hinj : Set.InjOn ψ (Finset.range T) := by
      intro t₁ _ t₂ _ heq
      simp only [ψ] at heq
      have : t₁ * m.factorial = t₂ * m.factorial := by omega
      exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m) this
    have hmem : ∀ t ∈ Finset.range T, ψ t ∈ Finset.Icc 1 n := by
      intro t ht
      rw [Finset.mem_range] at ht
      rw [Finset.mem_Icc]
      refine ⟨by simp [ψ], ?_⟩
      simp only [ψ]
      have h1 : t * m.factorial ≤ T * m.factorial := Nat.mul_le_mul_right _ ht.le
      have h2 : T * (4 * (m + 1) * m.factorial) ≤ n := Nat.div_mul_le_self n _
      have hmf1 : 1 ≤ m.factorial := Nat.factorial_pos m
      nlinarith
    have hsum_le : ∑ t ∈ Finset.range T, (distZ ((((ψ t) ^ m : ℕ) : ℝ) * v)) ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 n, (distZ (((k ^ m : ℕ) : ℝ) * v)) ^ 2 := by
      rw [← Finset.sum_image (f := fun k => (distZ (((k ^ m : ℕ) : ℝ) * v)) ^ 2) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => by
          rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
          exact hmem t ht)
        (fun _ _ _ => sq_nonneg _)
    refine le_trans ?_ hsum_le
    have hterm : ∀ t ∈ Finset.range T,
        (1 / (2 * (m.factorial : ℝ))) ^ 2 ≤ (distZ ((((ψ t) ^ m : ℕ) : ℝ) * v)) ^ 2 := by
      intro t ht
      rw [Finset.mem_range] at ht
      apply pow_le_pow_left₀ (by positivity)
      -- (ψ t)^m ≡ 1 (mod m!)
      have hmod : (ψ t) ^ m ≡ 1 [MOD m.factorial] := by
        have h1 : ψ t ≡ 1 [MOD m.factorial] := by
          simp only [ψ, Nat.ModEq]
          rw [Nat.add_mul_mod_self_right]
        simpa using h1.pow m
      have hsub_dvd : m.factorial ∣ (ψ t) ^ m - 1 := by
        have hge : 1 ≤ (ψ t) ^ m := one_le_pow₀ (by simp [ψ])
        exact (Nat.modEq_iff_dvd' hge).mp hmod.symm
      obtain ⟨q, hq⟩ := hsub_dvd
      have hpow_eq : (((ψ t) ^ m : ℕ) : ℝ) = 1 + (q : ℝ) * (m.factorial : ℝ) := by
        have h1 : (ψ t) ^ m = 1 + m.factorial * q := by
          have hge : 1 ≤ (ψ t) ^ m := one_le_pow₀ (by simp [ψ])
          omega
        have h2 : (((ψ t) ^ m : ℕ) : ℝ) = ((1 + m.factorial * q : ℕ) : ℝ) := by rw [h1]
        rw [Nat.cast_pow]; push_cast at h2; linarith
      have hv_split : (((ψ t) ^ m : ℕ) : ℝ) * v =
          ((a : ℝ) / (m.factorial : ℝ) + (((ψ t) ^ m : ℕ) : ℝ) * r / (m.factorial : ℝ)) +
            (((q : ℤ) * a : ℤ) : ℝ) := by
        have hvr : v = ((a : ℝ) + r) / (m.factorial : ℝ) := by
          simp only [r]
          have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
          field_simp [hmf]
          ring
        rw [hvr]
        have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
        calc (((ψ t) ^ m : ℕ) : ℝ) * (((a : ℝ) + r) / (m.factorial : ℝ))
            = (((ψ t) ^ m : ℕ) : ℝ) * (a : ℝ) / (m.factorial : ℝ) +
                (((ψ t) ^ m : ℕ) : ℝ) * r / (m.factorial : ℝ) := by ring
          _ = (1 + (q : ℝ) * (m.factorial : ℝ)) * (a : ℝ) / (m.factorial : ℝ) +
                (((ψ t) ^ m : ℕ) : ℝ) * r / (m.factorial : ℝ) := by rw [hpow_eq]
          _ = ((a : ℝ) / (m.factorial : ℝ) + (((ψ t) ^ m : ℕ) : ℝ) * r / (m.factorial : ℝ)) +
                (((q : ℤ) * a : ℤ) : ℝ) := by push_cast; field_simp [hmf]; ring
      rw [hv_split, distZ_add_int]
      have hpsi_le : (ψ t : ℝ) ≤ (n : ℝ) / (2 * ((m : ℝ) + 1)) := by
        have h1 : t * m.factorial ≤ T * m.factorial := Nat.mul_le_mul_right _ ht.le
        have h2 : T * (4 * (m + 1) * m.factorial) ≤ n := Nat.div_mul_le_self n _
        have h3 : (1 + t * m.factorial) * (2 * (m + 1)) ≤ n := by
          have hmf1 : 1 ≤ m.factorial := Nat.factorial_pos m
          nlinarith
        have h4 : (ψ t : ℝ) * (2 * ((m : ℝ) + 1)) ≤ (n : ℝ) := by
          simp only [ψ]; exact_mod_cast h3
        rwa [le_div_iff₀ (by positivity)]
      have herr : distZ ((((ψ t) ^ m : ℕ) : ℝ) * r / (m.factorial : ℝ)) ≤
          1 / (2 * (m.factorial : ℝ)) := by
        have h0 : distZ ((((ψ t) ^ m : ℕ) : ℝ) * r / (m.factorial : ℝ)) ≤
            |((((ψ t) ^ m : ℕ) : ℝ) * r / (m.factorial : ℝ))| := by
          simpa using distZ_le_abs_sub_int ((((ψ t) ^ m : ℕ) : ℝ) * r / (m.factorial : ℝ)) 0
        refine le_trans h0 ?_
        rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg ((ψ t) ^ m)),
          abs_of_pos (by positivity : (0 : ℝ) < (m.factorial : ℝ)), Nat.cast_pow]
        have h1 : (ψ t : ℝ) ^ m * |r| ≤ 1 / 2 := by
          calc (ψ t : ℝ) ^ m * |r|
              ≤ ((n : ℝ) / (2 * ((m : ℝ) + 1))) ^ m * (D / (n : ℝ) ^ m) :=
                mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hpsi_le m) hcase2.le
                  (abs_nonneg _) (by positivity)
            _ = 1 / 2 := by
                simp only [D, div_pow]
                have hn_ne : (n : ℝ) ^ m ≠ 0 := by positivity
                have hm_ne : (2 * ((m : ℝ) + 1)) ^ m ≠ 0 := by positivity
                field_simp [hn_ne, hm_ne]
        calc (ψ t : ℝ) ^ m * |r| / (m.factorial : ℝ)
            ≤ (1 / 2) / (m.factorial : ℝ) := div_le_div_of_nonneg_right h1 (by positivity)
          _ = 1 / (2 * (m.factorial : ℝ)) := by rw [div_div]
      have hsub := distZ_sub_le ((a : ℝ) / (m.factorial : ℝ))
        ((((ψ t) ^ m : ℕ) : ℝ) * r / (m.factorial : ℝ))
      have hhalf : 1 / (m.factorial : ℝ) = 2 * (1 / (2 * (m.factorial : ℝ))) := by
        have : (m.factorial : ℝ) ≠ 0 := by positivity
        field_simp [this]
      linarith
    have hsum_lb := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lb
    refine le_trans ?_ hsum_lb
    have hT_lb : (n : ℝ) / (8 * ((m : ℝ) + 1) * (m.factorial : ℝ)) ≤ (T : ℝ) := by
      have h1 : n ≤ 2 * (T * (4 * (m + 1) * m.factorial)) := by
        have hdiv : n < T * (4 * (m + 1) * m.factorial) + 4 * (m + 1) * m.factorial :=
          Nat.lt_div_mul_add (a := n) (b := 4 * (m + 1) * m.factorial) (by positivity)
        have hle : 4 * (m + 1) * m.factorial ≤ T * (4 * (m + 1) * m.factorial) :=
          Nat.le_mul_of_pos_left _ hT1
        omega
      have h2 : (n : ℝ) ≤ (T : ℝ) * (8 * ((m : ℝ) + 1) * (m.factorial : ℝ)) := by
        have : (n : ℝ) ≤ (2 * (T * (4 * (m + 1) * m.factorial)) : ℕ) := Nat.cast_le.mpr h1
        push_cast at this; linarith
      rwa [div_le_iff₀ (by positivity)]
    have hc_le : c ≤ c4 := le_trans (min_le_right _ _) (min_le_right _ _)
    calc c * (n : ℝ) ^ (1 / 4 : ℝ)
        ≤ c4 * (n : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hc_le (by positivity)
      _ ≤ c4 * (n : ℝ) := mul_le_mul_of_nonneg_left hn_ge_pow (by positivity)
      _ = ((n : ℝ) / (8 * ((m : ℝ) + 1) * (m.factorial : ℝ))) *
            (1 / (2 * (m.factorial : ℝ))) ^ 2 := by simp only [c4]; ring
      _ ≤ (T : ℝ) * (1 / (2 * (m.factorial : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_right hT_lb (by positivity)

private lemma tendsto_tail_integral (m : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((m : ℝ) + 1 / 2) *
        ∫ u in (η m n)..(Real.pi / 2), |F m n u|) atTop (nhds 0) := by
  -- Show there exist c > 0 and N₀ such that for n ≥ N₀ and u ∈ [η m n, π/2],
  -- |F m n u| ≤ exp(-c * n^(1/4))
  have hexp_bound : ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ u ∈ Set.Icc (η m n) (Real.pi / 2),
      |F m n u| ≤ Real.exp (-c * (n : ℝ) ^ (1 / 4 : ℝ)) := by
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨1 / 2, by norm_num, 1, ?_⟩
      intro n hn u hu
      have hF : |F 0 n u| = (Real.cos u) ^ n := by
        unfold F
        simp only [pow_zero, Nat.cast_one, one_mul, Finset.prod_const, Nat.card_Icc,
          Nat.add_sub_cancel]
        rw [abs_pow, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [eta_pos (m := 0) hn, hu.1, Real.pi_pos], hu.2⟩)]
      rw [hF]
      have hcos := cos_le_exp_neg_sq_div_two (le_trans (eta_pos (m := 0) hn).le hu.1) hu.2
      calc (Real.cos u) ^ n
          ≤ (Real.exp (-u ^ 2 / 2)) ^ n := pow_le_pow_left₀
            (Real.cos_nonneg_of_mem_Icc ⟨by linarith [eta_pos (m := 0) hn, hu.1, Real.pi_pos], hu.2⟩) hcos n
        _ = Real.exp ((n : ℝ) * (-u ^ 2 / 2)) := (Real.exp_nat_mul _ n).symm
        _ ≤ Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hη2 : (η 0 n) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (eta_pos hn).le hu.1 2
            have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
            have hpow : (n : ℝ) * (η 0 n) ^ 2 = (n : ℝ) ^ (1 / 4 : ℝ) := by
              unfold η
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
              nth_rw 1 [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_add hn0]
              congr 1; norm_num
            nlinarith
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      obtain ⟨c, hcpos, N₀, hN₀⟩ := sum_distZ_sq_lower_bound hm1
      refine ⟨(Real.pi ^ 2 / 2) * c, by positivity, N₀, ?_⟩
      intro n hn u hu
      set v := u / Real.pi
      have hv : v ∈ Set.Icc (η m n / Real.pi) (1 / 2) := by
        constructor
        · exact div_le_div_of_nonneg_right hu.1 Real.pi_pos.le
        · rw [div_le_iff₀ Real.pi_pos]; linarith [hu.2]
      have hprod : |F m n u| ≤ Real.exp (-(Real.pi ^ 2 / 2) *
          ∑ k ∈ Finset.Icc 1 n, (distZ (((k ^ m : ℕ) : ℝ) * v)) ^ 2) := by
        unfold F
        rw [Finset.abs_prod]
        calc ∏ k ∈ Finset.Icc 1 n, |Real.cos (((k ^ m : ℕ) : ℝ) * u)|
            = ∏ k ∈ Finset.Icc 1 n, |Real.cos (Real.pi * (((k ^ m : ℕ) : ℝ) * v))| := by
              apply Finset.prod_congr rfl
              intro k _
              congr 2
              simp only [v]
              field_simp [Real.pi_ne_zero]
          _ ≤ ∏ k ∈ Finset.Icc 1 n,
                Real.exp (-(Real.pi ^ 2 / 2) * (distZ (((k ^ m : ℕ) : ℝ) * v)) ^ 2) :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _)
                (fun k _ => abs_cos_pi_mul_le_exp_distZ _)
          _ = Real.exp (-(Real.pi ^ 2 / 2) *
                ∑ k ∈ Finset.Icc 1 n, (distZ (((k ^ m : ℕ) : ℝ) * v)) ^ 2) := by
              rw [← Real.exp_sum, Finset.mul_sum]
      refine le_trans hprod (Real.exp_le_exp.mpr ?_)
      have hlb := hN₀ n hn v hv
      nlinarith [Real.pi_pos]
  obtain ⟨c, hcpos, N₀, hN₀⟩ := hexp_bound
  have hlow : ∀ᶠ n : ℕ in atTop,
      (0 : ℝ) ≤ (n : ℝ) ^ ((m : ℝ) + 1 / 2) * ∫ u in (η m n)..(Real.pi / 2), |F m n u| := by
    have hη_le : ∀ᶠ n : ℕ in atTop, η m n ≤ Real.pi / 2 :=
      (tendsto_eta m).eventually (Iic_mem_nhds (by positivity))
    filter_upwards [eventually_ge_atTop 1, hη_le] with n hn hle
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hle (fun _ _ => abs_nonneg _))
  have hup : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((m : ℝ) + 1 / 2) * ∫ u in (η m n)..(Real.pi / 2), |F m n u| ≤
        (Real.pi / 2) * ((n : ℝ) ^ ((m : ℝ) + 1 / 2) * Real.exp (-c * (n : ℝ) ^ (1 / 4 : ℝ))) := by
    have hη_le : ∀ᶠ n : ℕ in atTop, η m n ≤ Real.pi / 2 :=
      (tendsto_eta m).eventually (Iic_mem_nhds (by positivity))
    filter_upwards [eventually_ge_atTop (max 1 N₀), hη_le] with n hn hle
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hnN : N₀ ≤ n := le_trans (le_max_right _ _) hn
    have hint : ∫ u in (η m n)..(Real.pi / 2), |F m n u| ≤
        (Real.pi / 2) * Real.exp (-c * (n : ℝ) ^ (1 / 4 : ℝ)) := by
      calc ∫ u in (η m n)..(Real.pi / 2), |F m n u|
          ≤ ∫ _ in (η m n)..(Real.pi / 2), Real.exp (-c * (n : ℝ) ^ (1 / 4 : ℝ)) := by
            apply intervalIntegral.integral_mono_on hle
            · exact (continuous_abs.comp (continuous_F m n)).intervalIntegrable _ _
            · exact continuous_const.intervalIntegrable _ _
            · exact hN₀ n hnN
        _ = (Real.pi / 2 - η m n) * Real.exp (-c * (n : ℝ) ^ (1 / 4 : ℝ)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ (Real.pi / 2) * Real.exp (-c * (n : ℝ) ^ (1 / 4 : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            linarith [eta_pos (m := m) hn1]
    have hmul := mul_le_mul_of_nonneg_left hint (by positivity : 0 ≤ (n : ℝ) ^ ((m : ℝ) + 1 / 2))
    linarith
  have ht_up : Tendsto (fun n : ℕ =>
      (Real.pi / 2) * ((n : ℝ) ^ ((m : ℝ) + 1 / 2) * Real.exp (-c * (n : ℝ) ^ (1 / 4 : ℝ))))
      atTop (nhds 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_rpow hcpos (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
      (Real.pi / 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_up hlow hup

/-! ### Section 5: Assemble the asymptotic equivalence -/

private lemma isEquivalent_maxCoeff (m : ℕ) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (OMA.S_oeis_a359319.maxCoeff m n : ℝ))
      (fun n : ℕ => Real.sqrt (4 * (m : ℝ) + 2) * 2 ^ n /
        (Real.sqrt Real.pi * (n : ℝ) ^ ((m : ℝ) + 1 / 2))) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · set K : ℝ := Real.sqrt (2 / (Real.pi * (2 * (m : ℝ) + 1)))
    have hK_const : ∀ n : ℕ, 1 ≤ n →
        (2 ^ n * 2 / Real.pi) /
          (Real.sqrt (4 * (m : ℝ) + 2) * 2 ^ n /
            (Real.sqrt Real.pi * (n : ℝ) ^ ((m : ℝ) + 1 / 2))) =
          K * (n : ℝ) ^ ((m : ℝ) + 1 / 2) := by
      intro n hn
      have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hsq4 : Real.sqrt (4 * (m : ℝ) + 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hK_eq : 2 * Real.sqrt Real.pi / (Real.pi * Real.sqrt (4 * (m : ℝ) + 2)) = K := by
        simp only [K]
        have hpos : 0 ≤ 2 * Real.sqrt Real.pi / (Real.pi * Real.sqrt (4 * (m : ℝ) + 2)) := by
          positivity
        rw [← Real.sqrt_sq hpos]
        congr 1
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by positivity)]
        have h1' : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
        have h2' : (4 * (m : ℝ) + 2) ≠ 0 := by positivity
        field_simp [hpi, h1', h2']
        ring
      rw [← hK_eq]
      field_simp [h2n, hpi, hsqpi, hsq4]
    have hK_lim : K * Real.sqrt (Real.pi * (2 * (m : ℝ) + 1) / 2) = 1 := by
      simp only [K]
      rw [← Real.sqrt_mul (by positivity)]
      have hne : Real.pi * (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      rw [show 2 / (Real.pi * (2 * (m : ℝ) + 1)) * (Real.pi * (2 * (m : ℝ) + 1) / 2) = 1 by
        field_simp [hne]]
      exact Real.sqrt_one
    have hη_le : ∀ᶠ n : ℕ in atTop, η m n ≤ Real.pi / 2 :=
      (tendsto_eta m).eventually (Iic_mem_nhds (by positivity))
    have hup : ∀ᶠ n : ℕ in atTop,
        (OMA.S_oeis_a359319.maxCoeff m n : ℝ) /
          (Real.sqrt (4 * (m : ℝ) + 2) * 2 ^ n /
            (Real.sqrt Real.pi * (n : ℝ) ^ ((m : ℝ) + 1 / 2))) ≤
          K * ((n : ℝ) ^ ((m : ℝ) + 1 / 2) * (∫ u in (0 : ℝ)..(η m n), F m n u) +
            (n : ℝ) ^ ((m : ℝ) + 1 / 2) * (∫ u in (η m n)..(Real.pi / 2), |F m n u|)) := by
      filter_upwards [eventually_ge_atTop 1, hη_le] with n hn hle
      have hden_pos : 0 < Real.sqrt (4 * (m : ℝ) + 2) * 2 ^ n /
          (Real.sqrt Real.pi * (n : ℝ) ^ ((m : ℝ) + 1 / 2)) := by positivity
      have hbound := maxCoeff_le_fourier (eta_pos hn).le hle
        (fun u hu => F_nonneg_on_Icc_eta hn hu.1 hu.2)
      calc (OMA.S_oeis_a359319.maxCoeff m n : ℝ) /
            (Real.sqrt (4 * (m : ℝ) + 2) * 2 ^ n /
              (Real.sqrt Real.pi * (n : ℝ) ^ ((m : ℝ) + 1 / 2)))
          ≤ ((2 ^ n * 2 / Real.pi) *
              ((∫ u in (0 : ℝ)..(η m n), F m n u) + ∫ u in (η m n)..(Real.pi / 2), |F m n u|)) /
            (Real.sqrt (4 * (m : ℝ) + 2) * 2 ^ n /
              (Real.sqrt Real.pi * (n : ℝ) ^ ((m : ℝ) + 1 / 2))) :=
            div_le_div_of_nonneg_right hbound hden_pos.le
        _ = (2 ^ n * 2 / Real.pi) /
              (Real.sqrt (4 * (m : ℝ) + 2) * 2 ^ n /
                (Real.sqrt Real.pi * (n : ℝ) ^ ((m : ℝ) + 1 / 2))) *
              ((∫ u in (0 : ℝ)..(η m n), F m n u) + ∫ u in (η m n)..(Real.pi / 2), |F m n u|) := by
            ring
        _ = K * (n : ℝ) ^ ((m : ℝ) + 1 / 2) *
              ((∫ u in (0 : ℝ)..(η m n), F m n u) + ∫ u in (η m n)..(Real.pi / 2), |F m n u|) := by
            rw [hK_const n hn]
        _ = K * ((n : ℝ) ^ ((m : ℝ) + 1 / 2) * (∫ u in (0 : ℝ)..(η m n), F m n u) +
              (n : ℝ) ^ ((m : ℝ) + 1 / 2) * (∫ u in (η m n)..(Real.pi / 2), |F m n u|)) := by
            ring
    have hlow : ∀ᶠ n : ℕ in atTop,
        K * (Real.cos (η m n) * ((n : ℝ) ^ ((m : ℝ) + 1 / 2) * (∫ u in (0 : ℝ)..(η m n), F m n u)) -
            (n : ℝ) ^ ((m : ℝ) + 1 / 2) * (∫ u in (η m n)..(Real.pi / 2), |F m n u|)) ≤
        (OMA.S_oeis_a359319.maxCoeff m n : ℝ) /
          (Real.sqrt (4 * (m : ℝ) + 2) * 2 ^ n /
            (Real.sqrt Real.pi * (n : ℝ) ^ ((m : ℝ) + 1 / 2))) := by
      filter_upwards [eventually_ge_atTop 1, hη_le] with n hn hle
      have hden_pos : 0 < Real.sqrt (4 * (m : ℝ) + 2) * 2 ^ n /
          (Real.sqrt Real.pi * (n : ℝ) ^ ((m : ℝ) + 1 / 2)) := by positivity
      have hbound := fourier_le_maxCoeff (eta_pos hn).le hle
        (fun u hu => F_nonneg_on_Icc_eta hn hu.1 hu.2)
      calc K * (Real.cos (η m n) *
              ((n : ℝ) ^ ((m : ℝ) + 1 / 2) * (∫ u in (0 : ℝ)..(η m n), F m n u)) -
              (n : ℝ) ^ ((m : ℝ) + 1 / 2) * (∫ u in (η m n)..(Real.pi / 2), |F m n u|))
          = K * (n : ℝ) ^ ((m : ℝ) + 1 / 2) *
              (Real.cos (η m n) * (∫ u in (0 : ℝ)..(η m n), F m n u) -
                ∫ u in (η m n)..(Real.pi / 2), |F m n u|) := by ring
        _ = (2 ^ n * 2 / Real.pi) /
              (Real.sqrt (4 * (m : ℝ) + 2) * 2 ^ n /
                (Real.sqrt Real.pi * (n : ℝ) ^ ((m : ℝ) + 1 / 2))) *
              (Real.cos (η m n) * (∫ u in (0 : ℝ)..(η m n), F m n u) -
                ∫ u in (η m n)..(Real.pi / 2), |F m n u|) := by rw [← hK_const n hn]
        _ = ((2 ^ n * 2 / Real.pi) *
              (Real.cos (η m n) * (∫ u in (0 : ℝ)..(η m n), F m n u) -
                ∫ u in (η m n)..(Real.pi / 2), |F m n u|)) /
            (Real.sqrt (4 * (m : ℝ) + 2) * 2 ^ n /
              (Real.sqrt Real.pi * (n : ℝ) ^ ((m : ℝ) + 1 / 2))) := by ring
        _ ≤ (OMA.S_oeis_a359319.maxCoeff m n : ℝ) /
              (Real.sqrt (4 * (m : ℝ) + 2) * 2 ^ n /
                (Real.sqrt Real.pi * (n : ℝ) ^ ((m : ℝ) + 1 / 2))) :=
            div_le_div_of_nonneg_right hbound hden_pos.le
    have hcos1 : Tendsto (fun n : ℕ => Real.cos (η m n)) atTop (nhds 1) := by
      simpa [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp (tendsto_eta m)
    have ht_up : Tendsto (fun n : ℕ =>
        K * ((n : ℝ) ^ ((m : ℝ) + 1 / 2) * (∫ u in (0 : ℝ)..(η m n), F m n u) +
          (n : ℝ) ^ ((m : ℝ) + 1 / 2) * (∫ u in (η m n)..(Real.pi / 2), |F m n u|)))
        atTop (nhds 1) := by
      have h := ((tendsto_main_integral m).add (tendsto_tail_integral m)).const_mul K
      rw [add_zero, hK_lim] at h
      exact h
    have ht_low : Tendsto (fun n : ℕ =>
        K * (Real.cos (η m n) * ((n : ℝ) ^ ((m : ℝ) + 1 / 2) * (∫ u in (0 : ℝ)..(η m n), F m n u)) -
          (n : ℝ) ^ ((m : ℝ) + 1 / 2) * (∫ u in (η m n)..(Real.pi / 2), |F m n u|)))
        atTop (nhds 1) := by
      have h := ((hcos1.mul (tendsto_main_integral m)).sub (tendsto_tail_integral m)).const_mul K
      rw [one_mul, sub_zero, hK_lim] at h
      exact h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_low ht_up hlow hup
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (by positivity : (0 : ℝ) < Real.sqrt (4 * (m : ℝ) + 2) * 2 ^ n /
      (Real.sqrt Real.pi * (n : ℝ) ^ ((m : ℝ) + 1 / 2))).ne'

end OEIS_A359319_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a359319.main := by
  refine ⟨OEIS_A359319_Proof.isEquivalent_maxCoeff, ?_⟩
  have h3 := OEIS_A359319_Proof.isEquivalent_maxCoeff 3
  have heq : (fun n : ℕ => Real.sqrt 14 * 2 ^ n / (Real.sqrt Real.pi * (n : ℝ) ^ ((7 : ℝ) / 2))) =
      (fun n : ℕ => Real.sqrt (4 * ((3 : ℕ) : ℝ) + 2) * 2 ^ n /
        (Real.sqrt Real.pi * (n : ℝ) ^ (((3 : ℕ) : ℝ) + 1 / 2))) := by
    ext n; norm_num
  rw [heq]
  exact h3
