import OMAStatements.S_mo_409380
import Mathlib

/-!
Disproof of MathOverflow #409380 (`OMA.S_mo_409380.main`).

Counterexample: the lacunary power series `f(z) = ∑' k : ℕ, z ^ (2 ^ k)` on the open unit disc.
1. `f` is holomorphic on `Metric.ball 0 1` by uniform convergence on every smaller open ball
   `Metric.ball 0 R` (`R < 1`).
2. For `1 / 2 ≤ ‖z‖ < 1`, splitting the sum at `N = Nat.log 2 ⌊(1 - ‖z‖)⁻¹⌋₊ + 1` yields
   `‖f z‖ ≤ 5 * Real.log (1 / (1 - ‖z‖))`.
3. For any `0 < r₁, r₂ < 1` and any `K : ℕ`, isolating the `2 ^ K`-th Fourier mode of
   `g_{1 - r₁} - g_{1 - r₂}` gives the single-mode Bessel lower bound
   `2 * π * (r₂ ^ (2 ^ K) - r₁ ^ (2 ^ K)) ^ 2 ≤ ∫ θ in 0..2π, ‖g_{1 - r₁}(e^{iθ}) - g_{1 - r₂}(e^{iθ})‖ ^ 2`.
4. Given any `η ∈ (0, 1)`, taking `ε₁ = η / 2`, choosing `K` with `(1 - ε₁) ^ (2 ^ K) ≤ 1 / 4`,
   and setting `ε₂ = min (η / 2) (1 / (4 * 2 ^ K))` gives `(1 - ε₂) ^ (2 ^ K) ≥ 3 / 4` by
   Bernoulli's inequality, so the `L^2` squared distance is at least `2 * π * (1 / 2) ^ 2 = π / 2 > 1`.
-/

namespace MO409380Disproof

/-- The lacunary holomorphic function `f(z) = ∑_{k=0}^∞ z^{2^k}` on the open unit disc. -/
noncomputable def lacunary (z : ℂ) : ℂ :=
  ∑' k : ℕ, z ^ (2 ^ k)

private lemma summable_pow_two_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ => r ^ (2 ^ k)) :=
  Summable.of_nonneg_of_le
    (fun _ => pow_nonneg hr0 _)
    (fun _ => pow_le_pow_of_le_one hr0 hr1.le (Nat.le_of_lt Nat.lt_two_pow_self))
    (summable_geometric_of_lt_one hr0 hr1)

private lemma summable_complex_pow_two_pow {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ => z ^ (2 ^ k)) := by
  refine Summable.of_norm ?_
  simpa only [norm_pow] using summable_pow_two_pow (norm_nonneg z) hz

private lemma lacunary_differentiableOn :
    DifferentiableOn ℂ lacunary (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hzn : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  set R : ℝ := (‖z‖ + 1) / 2 with hR_def
  have hR0 : 0 ≤ R := by
    have := norm_nonneg z
    linarith
  have hR1 : R < 1 := by linarith
  have hzR : z ∈ Metric.ball (0 : ℂ) R := by
    simp only [Metric.mem_ball, dist_zero_right]
    linarith
  have hdiffR : DifferentiableOn ℂ lacunary (Metric.ball (0 : ℂ) R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (summable_pow_two_pow hR0 hR1)
      (fun k => (differentiable_pow (2 ^ k)).differentiableOn)
      Metric.isOpen_ball ?_
    intro k w hw
    have hwn : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg w) hwn.le _
  exact (hdiffR.differentiableAt (Metric.isOpen_ball.mem_nhds hzR)).differentiableWithinAt

private lemma lacunary_log_bound :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 / 2 : ℝ) ≤ ‖z‖ →
      ‖lacunary z‖ ≤ 5 * Real.log (1 / (1 - ‖z‖)) := by
  intro z hz hhalf
  have hr1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  set r : ℝ := ‖z‖ with hr_def
  have hr0 : 0 ≤ r := by linarith
  have h1mr : 0 < 1 - r := by linarith
  set t : ℝ := 1 / (1 - r) with ht_def
  have ht2 : 2 ≤ t := by
    rw [ht_def, le_div_iff₀ h1mr]
    linarith
  have ht0 : 0 < t := by linarith
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = ⌊t⌋₊ := ⟨⌊t⌋₊, rfl⟩
  have hm2 : 2 ≤ m := by
    rw [hm_def]
    exact Nat.le_floor (by norm_num; exact ht2)
  have hm0 : m ≠ 0 := by omega
  obtain ⟨N, hN_def⟩ : ∃ N : ℕ, N = Nat.log 2 m + 1 := ⟨Nat.log 2 m + 1, rfl⟩
  -- Upper bound on `N * log 2`
  have hpow_le_m : (2 : ℝ) ^ (Nat.log 2 m) ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hm0
  have hm_le_t : (m : ℝ) ≤ t := by
    rw [hm_def]
    exact Nat.floor_le ht0.le
  have hpow_le_t : (2 : ℝ) ^ (Nat.log 2 m) ≤ t := hpow_le_m.trans hm_le_t
  have hlog_pow : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log t := by
    have h := Real.log_le_log (by positivity) hpow_le_t
    rwa [Real.log_pow] at h
  have hlog2_le : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
  have hN_log2 : (N : ℝ) * Real.log 2 ≤ 2 * Real.log t := by
    have hNcast : (N : ℝ) = (Nat.log 2 m : ℝ) + 1 := by
      rw [hN_def]
      push_cast
      rfl
    rw [hNcast]
    linarith
  -- Lower bound on `2 ^ N`: `t < 2 ^ N`, so `r ^ (2 ^ N) ≤ 1 / 2`
  have hm_lt_pow : m < 2 ^ N := by
    rw [hN_def]
    exact Nat.lt_pow_succ_log_self (by norm_num) m
  have ht_lt_pow : t < (2 ^ N : ℝ) := by
    have h1 : t < (m : ℝ) + 1 := by
      rw [hm_def]
      exact Nat.lt_floor_add_one t
    have h2 : (m : ℝ) + 1 ≤ (2 ^ N : ℝ) := by exact_mod_cast hm_lt_pow
    linarith
  have h2N_mul : 1 ≤ (2 ^ N : ℝ) * (1 - r) := by
    have := (div_lt_iff₀ h1mr).mp ht_lt_pow
    linarith
  have hr_pow_N : r ^ (2 ^ N) ≤ 1 / 2 := by
    have hexp1 : r ≤ Real.exp (r - 1) := by
      have := Real.add_one_le_exp (r - 1)
      linarith
    have hexp2 : r ^ (2 ^ N) ≤ (Real.exp (r - 1)) ^ (2 ^ N) :=
      pow_le_pow_left₀ hr0 hexp1 _
    have hexp3 : (Real.exp (r - 1)) ^ (2 ^ N) = Real.exp ((2 ^ N : ℝ) * (r - 1)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_cast
    have hexp4 : Real.exp ((2 ^ N : ℝ) * (r - 1)) ≤ Real.exp (-1) := by
      apply Real.exp_le_exp.mpr
      linarith
    have hexp5 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by norm_num) ?_
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    linarith
  -- Bound the full sum by splitting at `N`
  have hsum : Summable (fun k : ℕ => r ^ (2 ^ k)) := summable_pow_two_pow hr0 hr1
  have hnorm_le : ‖lacunary z‖ ≤ ∑' k : ℕ, r ^ (2 ^ k) := by
    have h1 := norm_tsum_le_tsum_norm (by simpa only [norm_pow] using hsum :
      Summable (fun k : ℕ => ‖z ^ (2 ^ k)‖))
    simpa only [lacunary, norm_pow] using h1
  have hsplit : ∑' k : ℕ, r ^ (2 ^ k) =
      (∑ k ∈ Finset.range N, r ^ (2 ^ k)) + ∑' j : ℕ, r ^ (2 ^ (j + N)) :=
    (hsum.sum_add_tsum_nat_add N).symm
  have hhead : ∑ k ∈ Finset.range N, r ^ (2 ^ k) ≤ (N : ℝ) := by
    calc ∑ k ∈ Finset.range N, r ^ (2 ^ k)
        ≤ ∑ _k ∈ Finset.range N, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => pow_le_one₀ hr0 hr1.le
      _ = (N : ℝ) := by simp
  have htail_geom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) := by
    have := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
    simpa [pow_succ'] using this
  have htail : ∑' j : ℕ, r ^ (2 ^ (j + N)) ≤ 1 := by
    have hle : ∀ j : ℕ, r ^ (2 ^ (j + N)) ≤ (1 / 2 : ℝ) ^ (j + 1) := by
      intro j
      have hexp_ge : (j + 1) * 2 ^ N ≤ 2 ^ (j + N) := by
        calc (j + 1) * 2 ^ N
            ≤ 2 ^ j * 2 ^ N := Nat.mul_le_mul_right (2 ^ N) Nat.lt_two_pow_self
          _ = 2 ^ (j + N) := (pow_add 2 j N).symm
      calc r ^ (2 ^ (j + N))
          ≤ r ^ ((j + 1) * 2 ^ N) := pow_le_pow_of_le_one hr0 hr1.le hexp_ge
        _ = (r ^ (2 ^ N)) ^ (j + 1) := by rw [mul_comm, pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ (j + 1) := pow_le_pow_left₀ (pow_nonneg hr0 _) hr_pow_N _
    have hsum_shift : Summable (fun j : ℕ => r ^ (2 ^ (j + N))) :=
      Summable.of_nonneg_of_le (fun _ => pow_nonneg hr0 _) hle htail_geom
    calc ∑' j : ℕ, r ^ (2 ^ (j + N))
        ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) := hsum_shift.tsum_le_tsum hle htail_geom
      _ = (1 / 2 : ℝ) * ∑' j : ℕ, (1 / 2 : ℝ) ^ j := by
          simp_rw [pow_succ', tsum_mul_left]
      _ = (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ)⁻¹ := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = 1 := by norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (3 / 5 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hfinal : ((N : ℝ) + 1) ≤ 5 * Real.log t := by
    have hmul : ((N : ℝ) + 1) * Real.log 2 ≤ (5 * Real.log t) * Real.log 2 := by
      have h1 : ((N : ℝ) + 1) * Real.log 2 ≤ 3 * Real.log t := by linarith
      have hlogt_nonneg : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
      nlinarith
    exact le_of_mul_le_mul_right hmul hlog2_pos
  linarith

private lemma integral_exp_int_mul_I (n : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((n : ℂ) * Complex.I * θ) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [if_neg hn]
    have hc : (n : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have h2pi : Complex.exp ((n : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have heq : (n : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I n
    rw [h2pi]
    simp

private lemma integral_radialSlice_diff_mul_exp {r₁ r₂ : ℝ}
    (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) (K : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (lacunary ((r₂ : ℂ) * Complex.exp (θ * Complex.I)) -
        lacunary ((r₁ : ℂ) * Complex.exp (θ * Complex.I))) *
        Complex.exp (-((2 ^ K : ℕ) : ℂ) * Complex.I * θ) =
      ((r₂ ^ (2 ^ K) - r₁ ^ (2 ^ K) : ℝ) : ℂ) * (2 * Real.pi : ℂ) := by
  let F : ℕ → ℝ → ℂ := fun k θ =>
    ((r₂ ^ (2 ^ k) - r₁ ^ (2 ^ k) : ℝ) : ℂ) *
      Complex.exp ((((2 ^ k : ℤ) - (2 ^ K : ℤ) : ℤ) : ℂ) * Complex.I * θ)
  let bound : ℕ → ℝ → ℝ := fun k _ => r₂ ^ (2 ^ k) + r₁ ^ (2 ^ k)
  have hbound_sum : Summable (fun k : ℕ => r₂ ^ (2 ^ k) + r₁ ^ (2 ^ k)) :=
    (summable_pow_two_pow hr₂0.le hr₂1).add (summable_pow_two_pow hr₁0.le hr₁1)
  have hF_cont : ∀ k : ℕ, Continuous (F k) := by
    intro k
    exact continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  have hF_bound : ∀ k : ℕ, ∀ θ : ℝ, ‖F k θ‖ ≤ bound k θ := by
    intro k θ
    dsimp only [F, bound]
    rw [norm_mul, Complex.norm_real]
    have hexp_norm :
        ‖Complex.exp ((((2 ^ k : ℤ) - (2 ^ K : ℤ) : ℤ) : ℂ) * Complex.I * θ)‖ = 1 := by
      have heq : ((((2 ^ k : ℤ) - (2 ^ K : ℤ) : ℤ) : ℂ) * Complex.I * θ) =
          ((((2 ^ k : ℤ) - (2 ^ K : ℤ) : ℤ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, mul_one, Real.norm_eq_abs]
    have h1 : 0 ≤ r₂ ^ (2 ^ k) := pow_nonneg hr₂0.le _
    have h2 : 0 ≤ r₁ ^ (2 ^ k) := pow_nonneg hr₁0.le _
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hF_sum : ∀ θ : ℝ,
      HasSum (fun k => F k θ)
        ((lacunary ((r₂ : ℂ) * Complex.exp (θ * Complex.I)) -
          lacunary ((r₁ : ℂ) * Complex.exp (θ * Complex.I))) *
          Complex.exp (-((2 ^ K : ℕ) : ℂ) * Complex.I * θ)) := by
    intro θ
    have hz₂ : ‖(r₂ : ℂ) * Complex.exp (θ * Complex.I)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg hr₂0.le]
      exact hr₂1
    have hz₁ : ‖(r₁ : ℂ) * Complex.exp (θ * Complex.I)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg hr₁0.le]
      exact hr₁1
    have hs₂ : HasSum (fun k : ℕ => ((r₂ : ℂ) * Complex.exp (θ * Complex.I)) ^ (2 ^ k))
        (lacunary ((r₂ : ℂ) * Complex.exp (θ * Complex.I))) :=
      (summable_complex_pow_two_pow hz₂).hasSum
    have hs₁ : HasSum (fun k : ℕ => ((r₁ : ℂ) * Complex.exp (θ * Complex.I)) ^ (2 ^ k))
        (lacunary ((r₁ : ℂ) * Complex.exp (θ * Complex.I))) :=
      (summable_complex_pow_two_pow hz₁).hasSum
    have hs := (hs₂.sub hs₁).mul_right (Complex.exp (-((2 ^ K : ℕ) : ℂ) * Complex.I * θ))
    refine hs.congr_fun fun k => ?_
    dsimp only [F]
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← sub_mul]
    conv_rhs => rw [mul_assoc, ← Complex.exp_add]
    push_cast
    congr 2
    ring
  have hbound_int : IntervalIntegrable (fun t => ∑' n, bound n t)
      MeasureTheory.volume 0 (2 * Real.pi) := by
    dsimp only [bound]
    exact intervalIntegrable_const
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence bound
    (fun k => (hF_cont k).aestronglyMeasurable)
    (fun k => Filter.Eventually.of_forall fun θ _ => hF_bound k θ)
    (Filter.Eventually.of_forall fun _ _ => hbound_sum)
    hbound_int
    (Filter.Eventually.of_forall fun θ _ => hF_sum θ)
  have hterm : ∀ k : ℕ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), F k θ) =
        if k = K then ((r₂ ^ (2 ^ K) - r₁ ^ (2 ^ K) : ℝ) : ℂ) * (2 * Real.pi : ℂ) else 0 := by
    intro k
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    have hiff : ((2 ^ k : ℤ) - (2 ^ K : ℤ) = 0) ↔ k = K := by
      constructor
      · intro h
        have h1 : (2 ^ k : ℤ) = (2 ^ K : ℤ) := sub_eq_zero.mp h
        have h2 : (2 : ℕ) ^ k = (2 : ℕ) ^ K := by exact_mod_cast h1
        exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) h2
      · intro h
        subst h
        simp
    by_cases hk : k = K
    · subst hk
      simp
    · have hne : (2 ^ k : ℤ) - (2 ^ K : ℤ) ≠ 0 := mt hiff.mp hk
      simp [hk, hne]
  have hdom' : HasSum
      (fun k => if k = K then ((r₂ ^ (2 ^ K) - r₁ ^ (2 ^ K) : ℝ) : ℂ) * (2 * Real.pi : ℂ) else 0)
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (lacunary ((r₂ : ℂ) * Complex.exp (θ * Complex.I)) -
          lacunary ((r₁ : ℂ) * Complex.exp (θ * Complex.I))) *
          Complex.exp (-((2 ^ K : ℕ) : ℂ) * Complex.I * θ)) := by
    simpa only [hterm] using hdom
  exact hdom'.unique (hasSum_ite_eq K _)

private lemma continuous_lacunary_slice {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Continuous (fun θ : ℝ => lacunary ((r : ℂ) * Complex.exp (θ * Complex.I))) := by
  have hcont_on : ContinuousOn lacunary (Metric.ball (0 : ℂ) 1) :=
    lacunary_differentiableOn.continuousOn
  have hmap : Continuous (fun θ : ℝ => (r : ℂ) * Complex.exp (θ * Complex.I)) :=
    continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))
  refine hcont_on.comp_continuous hmap fun θ => ?_
  simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
    Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hr0.le]
  exact hr1

private lemma norm_sub_exp_sq (u : ℂ) (c : ℝ) (α : ℝ) :
    ‖u - (c : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖ ^ 2 =
      ‖u‖ ^ 2 - 2 * c * (u * Complex.exp (-(α : ℂ) * Complex.I)).re + c ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
  have hnorm_v : Complex.normSq ((c : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) = c ^ 2 := by
    rw [← Complex.sq_norm, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
      mul_one, Real.norm_eq_abs, sq_abs]
  have hconj : starRingEnd ℂ ((c : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) =
      (c : ℂ) * Complex.exp (-(α : ℂ) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [map_mul]
  rw [hnorm_v, hconj]
  have hre : (u * ((c : ℂ) * Complex.exp (-(α : ℂ) * Complex.I))).re =
      c * (u * Complex.exp (-(α : ℂ) * Complex.I)).re := by
    have : u * ((c : ℂ) * Complex.exp (-(α : ℂ) * Complex.I)) =
        (c : ℂ) * (u * Complex.exp (-(α : ℂ) * Complex.I)) := by ring
    rw [this, Complex.re_ofReal_mul]
  rw [hre]
  ring

private lemma bessel_single_mode {r₁ r₂ : ℝ}
    (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) (K : ℕ) :
    2 * Real.pi * (r₂ ^ (2 ^ K) - r₁ ^ (2 ^ K)) ^ 2 ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖lacunary ((r₁ : ℂ) * Complex.exp (θ * Complex.I)) -
          lacunary ((r₂ : ℂ) * Complex.exp (θ * Complex.I))‖ ^ 2 := by
  let h : ℝ → ℂ := fun θ =>
    lacunary ((r₂ : ℂ) * Complex.exp (θ * Complex.I)) -
      lacunary ((r₁ : ℂ) * Complex.exp (θ * Complex.I))
  set c : ℝ := r₂ ^ (2 ^ K) - r₁ ^ (2 ^ K)
  have hh_cont : Continuous h :=
    (continuous_lacunary_slice hr₂0 hr₂1).sub (continuous_lacunary_slice hr₁0 hr₁1)
  have h1_int : IntervalIntegrable (fun θ => ‖h θ‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    ((hh_cont.norm).pow 2).intervalIntegrable _ _
  have h2_cont : Continuous (fun θ : ℝ => h θ * Complex.exp (-((2 ^ K : ℕ) : ℂ) * Complex.I * θ)) :=
    hh_cont.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have h2_int : IntervalIntegrable
      (fun θ : ℝ => h θ * Complex.exp (-((2 ^ K : ℕ) : ℂ) * Complex.I * θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    h2_cont.intervalIntegrable _ _
  have h2re_int : IntervalIntegrable
      (fun θ : ℝ => 2 * c * (h θ * Complex.exp (-((2 ^ K : ℕ) : ℂ) * Complex.I * θ)).re)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Complex.continuous_re.comp h2_cont)).intervalIntegrable _ _
  have hnonneg :
      0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (‖h θ‖ ^ 2 - 2 * c * (h θ * Complex.exp (-((2 ^ K : ℕ) : ℂ) * Complex.I * θ)).re +
          c ^ 2) := by
    refine intervalIntegral.integral_nonneg (by positivity) fun θ _ => ?_
    have heq := norm_sub_exp_sq (h θ) c (((2 ^ K : ℕ) : ℝ) * θ)
    have harg : -((((2 ^ K : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I =
        -((2 ^ K : ℕ) : ℂ) * Complex.I * θ := by
      push_cast
      ring
    rw [harg] at heq
    rw [← heq]
    exact sq_nonneg _
  have hlin :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (‖h θ‖ ^ 2 - 2 * c * (h θ * Complex.exp (-((2 ^ K : ℕ) : ℂ) * Complex.I * θ)).re +
          c ^ 2)) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖h θ‖ ^ 2) -
        2 * c * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (h θ * Complex.exp (-((2 ^ K : ℕ) : ℂ) * Complex.I * θ)).re) +
        (∫ _θ in (0 : ℝ)..(2 * Real.pi), c ^ 2) := by
    rw [intervalIntegral.integral_add (h1_int.sub h2re_int) intervalIntegrable_const,
      intervalIntegral.integral_sub h1_int h2re_int,
      intervalIntegral.integral_const_mul]
  have hre_int :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (h θ * Complex.exp (-((2 ^ K : ℕ) : ℂ) * Complex.I * θ)).re) =
      c * (2 * Real.pi) := by
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm h2_int
    change (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (h θ * Complex.exp (-((2 ^ K : ℕ) : ℂ) * Complex.I * θ)).re) = _
    rw [show (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (h θ * Complex.exp (-((2 ^ K : ℕ) : ℂ) * Complex.I * θ)).re) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          h θ * Complex.exp (-((2 ^ K : ℕ) : ℂ) * Complex.I * θ)).re from hcomm]
    rw [integral_radialSlice_diff_mul_exp hr₁0 hr₁1 hr₂0 hr₂1 K]
    have : (((r₂ ^ (2 ^ K) - r₁ ^ (2 ^ K) : ℝ) : ℂ) * (2 * Real.pi : ℂ)) =
        (((c * (2 * Real.pi) : ℝ) : ℂ)) := by
      push_cast [c]
      ring
    rw [this, Complex.ofReal_re]
  have hconst_int : (∫ _θ in (0 : ℝ)..(2 * Real.pi), c ^ 2) = 2 * Real.pi * c ^ 2 := by
    simp [mul_comm]
  rw [hlin, hre_int, hconst_int] at hnonneg
  have hsymm :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖h θ‖ ^ 2) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖lacunary ((r₁ : ℂ) * Complex.exp (θ * Complex.I)) -
          lacunary ((r₂ : ℂ) * Complex.exp (θ * Complex.I))‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp only [h]
    rw [norm_sub_rev]
  linarith

end MO409380Disproof

/-- Disproof of MathOverflow #409380 (`OMA.S_mo_409380.main`). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409380.main) := by
  intro hmain
  have hcauchy := hmain MO409380Disproof.lacunary
    MO409380Disproof.lacunary_differentiableOn
    ⟨5, by norm_num, 1 / 2, ⟨by norm_num, by norm_num⟩, MO409380Disproof.lacunary_log_bound⟩
  obtain ⟨η, ⟨hη0, hη1⟩, hη_bound⟩ := hcauchy 1 one_pos
  set ε₁ : ℝ := η / 2 with hε₁_def
  have hε₁_mem : ε₁ ∈ Set.Ioo (0 : ℝ) η := ⟨by linarith, by linarith⟩
  set r₁ : ℝ := 1 - ε₁ with hr₁_def
  have hr₁0 : 0 < r₁ := by linarith
  have hr₁1 : r₁ < 1 := by linarith
  have htend : Filter.Tendsto (fun n : ℕ => r₁ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr₁0.le hr₁1
  have hev : ∀ᶠ n : ℕ in Filter.atTop, r₁ ^ n < 1 / 4 :=
    htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  have hr₁_pow : r₁ ^ (2 ^ K) ≤ 1 / 4 := by
    have hle : r₁ ^ (2 ^ K) ≤ r₁ ^ K :=
      pow_le_pow_of_le_one hr₁0.le hr₁1.le (Nat.le_of_lt Nat.lt_two_pow_self)
    linarith [hK K le_rfl]
  set ε₂ : ℝ := min (η / 2) (1 / (4 * ((2 ^ K : ℕ) : ℝ))) with hε₂_def
  have h2K_pos : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ) := by positivity
  have hε₂_pos : 0 < ε₂ := lt_min (by linarith) (by positivity)
  have hε₂_lt : ε₂ < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε₂_mem : ε₂ ∈ Set.Ioo (0 : ℝ) η := ⟨hε₂_pos, hε₂_lt⟩
  set r₂ : ℝ := 1 - ε₂ with hr₂_def
  have hr₂0 : 0 < r₂ := by linarith
  have hr₂1 : r₂ < 1 := by linarith
  have hε₂_le : ε₂ ≤ 1 / (4 * ((2 ^ K : ℕ) : ℝ)) := min_le_right _ _
  have hr₂_pow : (3 / 4 : ℝ) ≤ r₂ ^ (2 ^ K) := by
    have hbase : 1 + (-ε₂) = r₂ := by linarith
    have hge : (-2 : ℝ) ≤ -ε₂ := by linarith
    have hbern := one_add_mul_le_pow hge (2 ^ K)
    rw [hbase] at hbern
    have hmul : ((2 ^ K : ℕ) : ℝ) * ε₂ ≤ 1 / 4 := by
      have h1 : ((2 ^ K : ℕ) : ℝ) * ε₂ ≤ ((2 ^ K : ℕ) : ℝ) * (1 / (4 * ((2 ^ K : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hε₂_le h2K_pos.le
      have h2 : ((2 ^ K : ℕ) : ℝ) * (1 / (4 * ((2 ^ K : ℕ) : ℝ))) = 1 / 4 := by
        field_simp [h2K_pos.ne']
      linarith
    linarith
  have hc_ge : (1 / 2 : ℝ) ≤ r₂ ^ (2 ^ K) - r₁ ^ (2 ^ K) := by linarith
  have hupper :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖OMA.S_mo_409380.radialSlice MO409380Disproof.lacunary ε₁ θ -
          OMA.S_mo_409380.radialSlice MO409380Disproof.lacunary ε₂ θ‖ ^ 2 < 1 :=
    hη_bound ε₁ hε₁_mem ε₂ hε₂_mem
  have hlower := MO409380Disproof.bessel_single_mode hr₁0 hr₁1 hr₂0 hr₂1 K
  change ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖MO409380Disproof.lacunary ((r₁ : ℂ) * Complex.exp (θ * Complex.I)) -
        MO409380Disproof.lacunary ((r₂ : ℂ) * Complex.exp (θ * Complex.I))‖ ^ 2 < 1 at hupper
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsq : (1 / 4 : ℝ) ≤ (r₂ ^ (2 ^ K) - r₁ ^ (2 ^ K)) ^ 2 := by nlinarith
  have hpi_lb : (3 / 2 : ℝ) < 2 * Real.pi * (r₂ ^ (2 ^ K) - r₁ ^ (2 ^ K)) ^ 2 := by nlinarith
  linarith
