import FormalConjectures.Wikipedia.ChowlaLiouvilleConjecture
import Mathlib

/-!
Reduce shift-averaged Liouville correlations to two estimates on a common
prime interval. One bounds short exponential sums of multiplicative functions
far from character twists. The other bounds the real part of the twisted prime
sum from below. The divergence of the reciprocal-prime mass is proved here. The split follows
Matomäki, Radziwiłł and Tao, arXiv:1503.05121v3, Theorems 1.3 and 1.7,
and openai/math, OAI.NumberTheory.TwoPoint.ShortIntervals.MRTLiouvilleTheorem.

The finite Fourier argument is adapted from the merged uniform R1.H2 proof
by @justusklocke-cloud, here using Mathlib's ZMod.dft. The block averaging
argument is from the uniform R1 reduction by @jared-jasinski. The final
diagonal lemma is from the merged R1.H2 proof by @ivillar.
-/


/-!
The elementary Mertens estimates are adapted from PrimeNumberTheoremAnd,
Erdos970/MertensClassical.lean (Apache-2.0), commit
c39a751132c88b6e8080b74c74023fd95b3d8be0. The proof below uses a
bounded first-Mertens error and partial summation. The identification of
the constant in Mertens' second theorem is unnecessary for the prime tail.
-/
namespace ChowlaMertens
namespace Mertens

open _root_.Real _root_.Finset _root_.Filter _root_.Asymptotics _root_.Topology
open ArithmeticFunction hiding log

lemma sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa

theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)

lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]

theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

theorem mangoldt_lower {x : ℝ} (hx : 1 ≤ x) :
    let E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x
    E₁Λ x  ≥ -2 := by
  intro E₁Λ
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring

theorem mangoldt_upper {x : ℝ} (hx : 1 ≤ x) :
    let E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x
    E₁Λ x ≤ log 4 + 4 := by
  intro E₁Λ
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring

theorem sum_log_prime_div_eq (x : ℝ) :
    let E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
    ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x := by
  intro E₁p
  grind

theorem prime_le_mangoldt (x : ℝ) :
    let E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x
    let E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
    E₁p x ≤ E₁Λ x := by
  intro E₁Λ E₁p
  unfold E₁p E₁Λ; rw [sum_filter]
  gcongr with p _
  split_ifs with hp
  · simp [vonMangoldt_apply_prime hp]
  have : 0 ≤ Λ p := vonMangoldt_nonneg
  positivity

theorem prime_error_upper {x : ℝ} (hx : 1 ≤ x) :
    let E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
    E₁p x ≤ log 4 + 4 := by
  intro E₁p
  linarith [mangoldt_upper hx, prime_le_mangoldt x]

lemma prime_power_summand_nonnegative (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl

theorem sum_prime_powers_summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le prime_power_summand_nonnegative fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity

theorem prime_power_error_nonnegative :
    let E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0
    E₁ ≥ 0 := by
  intro E₁
  exact tsum_nonneg prime_power_summand_nonnegative

theorem mangoldt_le_prime_add_error {x : ℝ} (hx : 1 ≤ x) :
    let E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x
    let E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
    let E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0
    E₁Λ x ≤ E₁p x + E₁ := by
  intro E₁Λ E₁p E₁
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact sum_prime_powers_summable.sum_le_tsum _ fun p hp ↦ prime_power_summand_nonnegative p

theorem prime_error_lower {x : ℝ} (hx : 1 ≤ x) :
    let E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
    let E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0
    E₁p x ≥ -2 - E₁ := by
  intro E₁p E₁
  linarith [mangoldt_le_prime_add_error hx, mangoldt_lower hx]

theorem prime_error_bounded :
    let E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
    let E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0
    ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  intro E₁p E₁
  have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  refine ⟨log 4 + 6 + E₁, by linarith [prime_power_error_nonnegative], ?_⟩
  intro x hx
  exact abs_le.mpr ⟨by linarith [prime_error_lower hx], by linarith [prime_error_upper hx, prime_power_error_nonnegative]⟩

lemma sum_Ioc_one_eq_sum_Icc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa

private theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)

private theorem integrable_const_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)



private theorem integrable_E₁p_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    let E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  intro E₁p
  obtain ⟨c, hc1, hc2⟩ := prime_error_bounded
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop (disch := apply measurable_from_top))
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)

lemma deriv_log_log {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field

lemma integral_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)

lemma intervalIntegrable_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)

private theorem integ_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (integrable_const_div_mul_log_sq c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp

theorem sum_prime_div_eq (x : ℝ) :
    let E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
    let M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)
    let E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M
    ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p = log (log x) + M + E₂p x := by
  intro E₁p M E₂p
  ring

theorem reciprocal_error_formula {x : ℝ} (hx : 2 ≤ x) :
    let E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
    let M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)
    let E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) := by
  intro E₁p M E₂p
  unfold E₂p
  rw [sum_filter, ← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n : ℕ) : (if Nat.Prime n then (1 : ℝ) / n else 0) = (if Nat.Prime n then log n / n else 0) / log n := by
    split_ifs with h
    · have : log n ≠ 0 := by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx, sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter]
  rw [sum_log_prime_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if Nat.Prime n then log ↑n / ↑n else 0) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁p t / (t * log t ^2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter, sum_log_prime_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x / log x + (∫ (x : ℝ) in 2..x, E₁p x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁p t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁p_div_mul_log_sq (by rfl)) (integrable_E₁p_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact integrable_E₁p_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)

theorem reciprocal_error_bound {x : ℝ} (hx : 2 ≤ x) :
    let E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
    let E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0
    let M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)
    let E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x := by
  intro E₁p E₁ M E₂p
  have : 0 < log x := by apply log_pos; linarith
  have formula : E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) :=
    reciprocal_error_formula hx
  have lo (y : ℝ) (hy : 1 ≤ y) : -2 - E₁ ≤ E₁p y := prime_error_lower hy
  have hi (y : ℝ) (hy : 1 ≤ y) : E₁p y ≤ log 4 + 4 := prime_error_upper hy
  rw [formula, abs_le']
  constructor
  · grw [hi x (by linarith)]
    have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≥ (- 2 - E₁) / log x := calc
      _ ≥ ∫ t in Set.Ioi x, (-2 - E₁) / (t * log t^2) := by
        apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2 - E₁) hx)
          (integrable_E₁p_div_mul_log_sq hx) (by measurability)
        intro y hy; simp at hy
        have : 1 < y := by linarith
        have : 0 < log y := log_pos this
        gcongr; exact prime_error_lower (by linarith)
      _ = _ := integ_div_mul_log_sq (-2 - E₁) hx
    grw [this]
    grind
  grw [← lo x (by linarith)]
  have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
      _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
        apply MeasureTheory.setIntegral_mono_on (integrable_E₁p_div_mul_log_sq hx)
          (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
        intro y hy; simp at hy
        have : 1 < y := by linarith
        have : 0 < log y := log_pos this
        gcongr; exact prime_error_upper (by linarith)
      _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
  grw [this]
  grind

theorem sum_prime_div_eq_log_log :
    let E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
    let E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0
    let M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)
    let E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M
    ∃ C, ∀ x, 2 ≤ x →
    |∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1:ℝ) / p - log (log x)| ≤ C := by
  intro E₁p E₁ M E₂p
  use |M| + (log 4 + 6 + E₁) / log 2
  intro x hx
  have hdecomp : (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1:ℝ) / p) = log (log x) + M + E₂p x :=
    sum_prime_div_eq x
  have herror : |E₂p x| ≤ (log 4 + 6 + E₁) / log x := reciprocal_error_bound hx
  rw [hdecomp]
  calc
    _ = |M + E₂p x| := by ring_nf
    _ ≤ |M| + (log 4 + 6 + E₁) / log x := by exact (abs_add_le _ _).trans (add_le_add le_rfl herror)
    _ ≤ _ := by
      gcongr
      have : 0 < log 4 := by apply log_pos; norm_num
      linarith [prime_power_error_nonnegative]

end Mertens
end ChowlaMertens
open Filter Finset

theorem ChowlaMertens.prime_tail_diverges :
  ∀ A : ℝ, ∀ᶠ X : ℕ in atTop, A ≤ ∑ p ∈ (((Ioc 0 X).filter Nat.Prime) \ ((Ioc 0 ⌊Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))⌋₊).filter Nat.Prime)), 1 / (p : ℝ) := by
  intro A
  obtain ⟨C, hC⟩ := ChowlaMertens.Mertens.sum_prime_div_eq_log_log
  have log_grows : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ll := Real.tendsto_log_atTop.comp log_grows
  filter_upwards [ll.eventually_ge_atTop (4*(A+2*C)),
    log_grows.eventually_ge_atTop 1, eventually_ge_atTop 2] with X hlarge hlog hX
  let P := Real.exp ((Real.log (X:ℝ)) ^ (3/4:ℝ))
  have hp2 : 2 ≤ P := by
    have h := Real.one_le_rpow hlog (by norm_num : (0:ℝ) ≤ 3/4)
    dsimp [P]
    linarith [Real.add_one_le_exp ((Real.log (X:ℝ)) ^ (3/4:ℝ))]
  have hpX : P ≤ X := by
    calc
      _ ≤ Real.exp (Real.log (X:ℝ)) := Real.exp_le_exp.mpr
        (Real.rpow_le_self_of_one_le hlog (by norm_num))
      _ = _ := Real.exp_log (by exact_mod_cast (by omega : 0 < X))
  have hsub : ((Ioc 0 ⌊P⌋₊).filter Nat.Prime) ⊆ ((Ioc 0 X).filter Nat.Prime) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hm, hprime⟩
    have hfloor : ⌊P⌋₊ ≤ X := (Nat.floor_mono hpX).trans_eq (Nat.floor_natCast X)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,(mem_Ioc.mp hm).2.trans hfloor⟩, hprime⟩
  rw [sum_sdiff_eq_sub (f := fun p : ℕ => 1 / (p : ℝ)) hsub]
  have h1 := (abs_le.mp (hC X (by exact_mod_cast hX))).1
  rw [Nat.floor_natCast] at h1
  have h2 := (abs_le.mp (hC P hp2)).2
  have hid : Real.log (Real.log P) = (3/4:ℝ) * Real.log (Real.log X) := by
    simp only [P, Real.log_exp, Real.log_rpow (by linarith : 0 < Real.log (X : ℝ))]
  rw [hid] at h2
  change 4*(A+2*C) ≤ Real.log (Real.log (X : ℝ)) at hlarge
  change A ≤ (∑ p ∈ (Ioc 0 X).filter Nat.Prime, 1/(p:ℝ)) -
    ∑ p ∈ (Ioc 0 ⌊P⌋₊).filter Nat.Prime, 1/(p:ℝ)
  linarith

namespace OMA.ChowlaFiniteFourier

open Finset
open scoped BigOperators

/-- Shifting the window by `y` loses at most `2*y` for a function bounded by one. -/
theorem sum_range_le_shift_add (F : ℕ → ℝ) (hF : ∀ x, |F x| ≤ 1) (N y : ℕ) :
    (∑ x ∈ range N, F x) ≤ (∑ x ∈ range N, F (x+y)) + 2 * (y : ℝ) := by
  have hLeft : (∑ x ∈ range y, F x) ≤ (y : ℝ) := by
    calc
      _ ≤ ∑ x ∈ range y, (1 : ℝ) := sum_le_sum fun x _ => (abs_le.mp (hF x)).2
      _ = _ := by simp
  have hRight : -(y : ℝ) ≤ ∑ x ∈ range y, F (N+x) := by
    calc
      _ = ∑ x ∈ range y, (-1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun x _ => (abs_le.mp (hF (N+x))).1
  have hBalance : (∑ x ∈ range N, F x) + (∑ x ∈ range y, F (N+x)) =
      (∑ x ∈ range y, F x) + (∑ x ∈ range N, F (x+y)) := by
    calc
      _ = ∑ x ∈ range (N+y), F x := (sum_range_add F N y).symm
      _ = ∑ x ∈ range (y+N), F x := by rw [Nat.add_comm N y]
      _ = _ := by simpa only [Nat.add_comm y] using sum_range_add F y N
  linarith only [hLeft, hRight, hBalance]

private theorem sum_double_range (m : ℕ) :
    (∑ y ∈ range m, 2 * (y : ℝ)) + (m : ℝ) = (m : ℝ)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    push_cast
    nlinarith only [ih]

/-- Fix the signs before averaging translated windows of bounded correlations. -/
theorem exists_signs_shift_smoothing (f g : ℕ → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hg : ∀ x, |g x| ≤ 1) (N m b : ℕ) (hm : 0 < m) (_hmN : m ≤ N) :
    ∃ a : ℕ → ℝ, (∀ h, |a h| ≤ 1) ∧
      (∑ h ∈ range m, |∑ x ∈ range N, f (x+1) * g (b+x+h+1)|) ≤
        (∑ x ∈ range N, ∑ y ∈ range m,
          f (x+y+1) * (∑ h ∈ range m, a h * g (b+x+y+h+1))) / (m : ℝ) + (m : ℝ)^2 := by
  let corr (h : ℕ) : ℝ := ∑ x ∈ range N, f (x+1) * g (b+x+h+1)
  let a (h : ℕ) : ℝ := if 0 ≤ corr h then 1 else -1
  have ha (h : ℕ) : |a h| ≤ 1 := by
    by_cases hh : 0 ≤ corr h <;> simp [a, hh]
  have habs (h : ℕ) : |corr h| = a h * corr h := by
    by_cases hh : 0 ≤ corr h
    · simp [a, hh, abs_of_nonneg hh]
    · simp [a, hh, abs_of_neg (lt_of_not_ge hh)]
  refine ⟨a, ha, ?_⟩
  let F (h x : ℕ) : ℝ := a h * (f (x+1) * g (b+x+h+1))
  have hF (h x : ℕ) : |F h x| ≤ 1 := by
    have hfg : |f (x+1)| * |g (b+x+h+1)| ≤ (1 : ℝ) := by
      simpa only [one_mul] using mul_le_mul (hf (x+1)) (hg (b+x+h+1))
        (abs_nonneg (g (b+x+h+1))) (zero_le_one : (0 : ℝ) ≤ 1)
    simp only [F, abs_mul]
    simpa only [one_mul] using mul_le_mul (ha h) hfg
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (zero_le_one : (0 : ℝ) ≤ 1)
  let total : ℝ := ∑ h ∈ range m, |corr h|
  let shifted (y : ℕ) : ℝ := ∑ x ∈ range N,
    f (x+y+1) * (∑ h ∈ range m, a h * g (b+x+y+h+1))
  have hInterchange (y : ℕ) : (∑ h ∈ range m, ∑ x ∈ range N, F h (x+y)) = shifted y := by
    rw [sum_comm]
    unfold shifted
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro h _
    simp only [F, Nat.add_assoc]
    ring
  have hShift (y : ℕ) : total ≤ shifted y + (m : ℝ) * (2 * (y : ℝ)) := by
    calc
      total = ∑ h ∈ range m, ∑ x ∈ range N, F h x := by
        unfold total
        simp only [habs, corr, mul_sum, F]
      _ ≤ ∑ h ∈ range m, ((∑ x ∈ range N, F h (x+y)) + 2 * (y : ℝ)) :=
        sum_le_sum fun h _ => sum_range_le_shift_add (F h) (hF h) N y
      _ = _ := by simp only [sum_add_distrib, hInterchange, sum_const, card_range, nsmul_eq_mul]
  have hSum : (m : ℝ) * total ≤ (∑ y ∈ range m, shifted y) +
      (m : ℝ) * ∑ y ∈ range m, 2 * (y : ℝ) := by
    simpa only [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, ← mul_sum] using
      sum_le_sum (s := range m) (fun y _ => hShift y)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hError : (∑ y ∈ range m, 2 * (y : ℝ)) ≤ (m : ℝ)^2 := by
    linarith only [sum_double_range m, hmR.le]
  have hFinal : (m : ℝ) * total ≤ (∑ y ∈ range m, shifted y) + (m : ℝ) * (m : ℝ)^2 :=
    hSum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hError hmR.le))
  calc
    total ≤ ((∑ y ∈ range m, shifted y) + (m : ℝ) * (m : ℝ)^2) / (m : ℝ) :=
      (le_div_iff₀ hmR).2 (by simpa only [mul_comm total] using hFinal)
    _ = _ := by
      rw [add_div, mul_div_cancel_left₀ _ hmR.ne']
      unfold shifted
      rw [sum_comm]

end OMA.ChowlaFiniteFourier

namespace OMA.ChowlaFiniteFourier

open Finset
open scoped BigOperators

theorem smoothed_le_of_energy (f B : ℕ → ℕ → ℝ) (N m : ℕ) (e : ℝ)
    (hm : 0 < m) (hf : ∀ x y, |f x y| ≤ 1) (he : 0 ≤ e)
    (hE : ∑ x ∈ range N, ∑ y ∈ range m, B x y ^ 2 ≤ e * (m : ℝ)^3 * (N : ℝ)) :
    (∑ x ∈ range N, ∑ y ∈ range m, f x y * B x y) / (m : ℝ) ≤
      Real.sqrt e * (m : ℝ) * (N : ℝ) := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hNR : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hF : (∑ x ∈ range N, ∑ y ∈ range m, f x y ^ 2) ≤ (N : ℝ) * (m : ℝ) := by
    calc
      _ ≤ ∑ _x ∈ range N, ∑ _y ∈ range m, (1 : ℝ) := by
        apply sum_le_sum
        intro x _
        apply sum_le_sum
        intro y _
        have h : f x y ^ 2 ≤ (1 : ℝ)^2 := sq_le_sq.mpr (by simpa using hf x y)
        simpa using h
      _ = _ := by simp
  have hB : 0 ≤ ∑ x ∈ range N, ∑ y ∈ range m, B x y ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hCS : (∑ x ∈ range N, ∑ y ∈ range m, f x y * B x y)^2 ≤
      (∑ x ∈ range N, ∑ y ∈ range m, f x y ^ 2) *
        (∑ x ∈ range N, ∑ y ∈ range m, B x y ^ 2) := by
    simpa only [sum_product] using sum_mul_sq_le_sq_mul_sq
      ((range N) ×ˢ (range m)) (fun p => f p.1 p.2) (fun p => B p.1 p.2)
  have hs : (∑ x ∈ range N, ∑ y ∈ range m, f x y * B x y)^2 ≤
      (Real.sqrt e * (m : ℝ) * (N : ℝ) * (m : ℝ))^2 := by
    refine hCS.trans ((mul_le_mul hF hE hB (mul_nonneg hNR hmR.le)).trans_eq ?_)
    simp only [mul_pow, Real.sq_sqrt he]
    ring
  apply (div_le_iff₀ hmR).2
  refine (le_abs_self _).trans ?_
  have htarget : 0 ≤ Real.sqrt e * (m : ℝ) * (N : ℝ) * (m : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hmR.le) hNR) hmR.le
  simpa only [abs_of_nonneg htarget] using sq_le_sq.mp hs

end OMA.ChowlaFiniteFourier

namespace OMA.ChowlaFiniteFourier

open Finset
open scoped BigOperators ComplexConjugate

variable {Q : ℕ} [NeZero Q]

private theorem positive_dft (f : ZMod Q → ℂ) (k : ZMod Q) :
    ZMod.dft f (-k) = ∑ r : ZMod Q, f r * ZMod.stdAddChar (r * k) := by
  simp [ZMod.dft_apply, smul_eq_mul, mul_comm]

private theorem char_sum (n : ZMod Q) :
    ∑ k : ZMod Q, ZMod.stdAddChar (n * k) = if n = 0 then (Q : ℂ) else 0 := by
  split_ifs with hn
  · simp [hn, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar Q hn)

private theorem conj_char (a : ZMod Q) :
    conj (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

private theorem parseval_cyclic (f : ZMod Q → ℂ) :
    ∑ k : ZMod Q, ‖ZMod.dft f (-k)‖ ^ 2 = (Q : ℝ) * ∑ r : ZMod Q, ‖f r‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  calc
    _ = ∑ k : ZMod Q, ∑ r : ZMod Q, ∑ s : ZMod Q,
        (f r * conj (f s)) * ZMod.stdAddChar ((r - s) * k) := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [positive_dft, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, conj_char]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    _ = ∑ r : ZMod Q, ∑ s : ZMod Q, (f r * conj (f s)) *
        ∑ k : ZMod Q, ZMod.stdAddChar ((r - s) * k) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp only [char_sum, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring

private theorem transform_correlation (a g : ZMod Q → ℂ) (k : ZMod Q) :
    ZMod.dft (fun y => ∑ h : ZMod Q, a h * g (y + h)) (-k) =
      ZMod.dft g (-k) * ZMod.dft a (-(-k)) := by
  calc
    _ = ∑ h : ZMod Q, ∑ y : ZMod Q, a h * g (y + h) * ZMod.stdAddChar (y * k) := by
      simp only [positive_dft, Finset.sum_mul]
      exact Finset.sum_comm
    _ = ∑ h : ZMod Q, ∑ z : ZMod Q,
        a h * g z * ZMod.stdAddChar ((z - h) * k) := by
      apply Finset.sum_congr rfl
      intro h _
      exact Fintype.sum_equiv (Equiv.addRight h) _ _ (fun y => by simp)
    _ = _ := by
      simp only [positive_dft, Finset.mul_sum, Finset.sum_mul, mul_neg]
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro z _
      rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring

private theorem cyclic_energy_bound (a : ZMod Q → ℂ) (g : ℕ → ZMod Q → ℂ)
    (N : ℕ) (M : ℝ) (hG : ∀ k, (∑ x ∈ range N, ‖ZMod.dft (g x) (-k)‖ ^ 2) ≤ M) :
    (∑ x ∈ range N, ∑ y : ZMod Q, ‖∑ h : ZMod Q, a h * g x (y + h)‖ ^ 2) ≤
      M * ∑ h : ZMod Q, ‖a h‖ ^ 2 := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne Q))
  refine le_of_mul_le_mul_left ?_ hQ
  calc
    _ = ∑ x ∈ range N, ∑ k : ZMod Q,
        ‖ZMod.dft (fun y => ∑ h : ZMod Q, a h * g x (y + h)) (-k)‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => (parseval_cyclic _).symm)
    _ = ∑ k : ZMod Q, (∑ x ∈ range N, ‖ZMod.dft (g x) (-k)‖ ^ 2) *
        ‖ZMod.dft a (-(-k))‖ ^ 2 := by
      simp only [transform_correlation, norm_mul, mul_pow, Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ ∑ k : ZMod Q, M * ‖ZMod.dft a (-(-k))‖ ^ 2 := by
      exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hG k) (sq_nonneg _))
    _ = M * ((Q : ℝ) * ∑ h : ZMod Q, ‖a h‖ ^ 2) := by
      rw [← Finset.mul_sum, ← parseval_cyclic]
      congr 1
      exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
    _ = _ := by ring

private theorem sum_zmod_range {β : Type*} [AddCommMonoid β] (f : ZMod Q → β) :
    ∑ z : ZMod Q, f z = ∑ r ∈ range Q, f (r : ZMod Q) := by
  let e : ZMod Q ≃ Fin Q :=
    { toFun := fun z => ⟨z.val, z.val_lt⟩
      invFun := fun r => r.val
      left_inv := ZMod.natCast_zmod_val
      right_inv := fun r => Fin.ext (ZMod.val_natCast_of_lt r.isLt) }
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv e _ _ (fun z => congrArg f (ZMod.natCast_zmod_val z).symm)

private theorem char_nat_phase (k : ZMod Q) (r : ℕ) :
    ZMod.stdAddChar ((r : ZMod Q) * k) =
      Complex.exp ((2 * Real.pi * ((k.val : ℝ) / Q) * r : ℝ) * Complex.I) := by
  calc
    _ = ZMod.stdAddChar (((r * k.val : ℕ) : ℤ) : ZMod Q) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    _ = _ := by
      rw [ZMod.stdAddChar_coe]
      congr 1
      push_cast
      ring

/-- Padding the short sign sequence by zero lets the (2m)-point transform
control the smoothed correlations. The indices (y+h<2m) do not wrap. -/
theorem energy_from_spectrum (a g : ℕ → ℝ) (N m b : ℕ) (e : ℝ)
    (hm : 0 < m) (he : 0 ≤ e) (ha : ∀ h, |a h| ≤ 1)
    (hg : ∀ α : ℝ, (∑ x ∈ range N, ‖∑ r ∈ range (2*m),
      (g (b+x+r+1) : ℂ) * Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖^2) ≤
      e * (m : ℝ)^2 * (N : ℝ)) :
    (∑ x ∈ range N, ∑ y ∈ range m, (∑ h ∈ range m, a h * g (b+x+y+h+1))^2) ≤
      e * (m : ℝ)^3 * (N : ℝ) := by
  let _ : NeZero (2*m) := ⟨by omega⟩
  let A (z : ZMod (2*m)) : ℂ := if z.val < m then (a z.val : ℂ) else 0
  let G (x : ℕ) (z : ZMod (2*m)) : ℂ := (g (b+x+z.val+1) : ℂ)
  let M := e * (m : ℝ)^2 * (N : ℝ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hphase (x : ℕ) (k : ZMod (2*m)) :
      ZMod.dft (G x) (-k) = ∑ r ∈ range (2*m), (g (b+x+r+1) : ℂ) *
        Complex.exp ((2 * Real.pi * ((k.val : ℝ) / (2*m : ℕ)) * r : ℝ) * Complex.I) := by
    rw [positive_dft, sum_zmod_range]
    apply Finset.sum_congr rfl
    intro r hr
    rw [char_nat_phase]
    simp [G, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)]
  have hG (k : ZMod (2*m)) : (∑ x ∈ range N, ‖ZMod.dft (G x) (-k)‖^2) ≤ M := by
    simp only [hphase]
    exact hg _
  have hsub : range m ⊆ range (2*m) := range_mono (by omega)
  have hA (h : ℕ) (hh : h ∈ range m) : A (h : ZMod (2*m)) = (a h : ℂ) := by
    have hh' := Finset.mem_range.mp hh
    simp [A, ZMod.val_natCast_of_lt (show h < 2*m by omega), hh']
  have hAz (h : ℕ) (hh : h ∈ range (2*m)) (hn : h ∉ range m) :
      A (h : ZMod (2*m)) = 0 := by
    simpa only [A, ZMod.val_natCast_of_lt (Finset.mem_range.mp hh), Finset.mem_range,
      if_neg] using (show (if h < m then (a h : ℂ) else 0) = 0 from if_neg (mt Finset.mem_range.mpr hn))
  have hsign : ∑ h : ZMod (2*m), ‖A h‖^2 ≤ (m : ℝ) := by
    rw [sum_zmod_range]
    rw [← Finset.sum_subset hsub (f := fun h : ℕ => ‖A (h : ZMod (2*m))‖^2)
      (fun h hh hn => by simp [hAz h hh hn])]
    calc
      _ ≤ ∑ _h ∈ range m, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro h hh
        rw [hA h hh, Complex.norm_real, Real.norm_eq_abs]
        simpa using (sq_le_sq.mpr (by simpa using ha h) : (a h)^2 ≤ (1:ℝ)^2)
      _ = _ := by simp
  have hcorr (x y : ℕ) (hy : y ∈ range m) :
      (∑ h : ZMod (2*m), A h * G x ((y : ZMod (2*m)) + h)) =
        ((∑ h ∈ range m, a h * g (b+x+y+h+1) : ℝ) : ℂ) := by
    rw [sum_zmod_range, Complex.ofReal_sum]
    rw [← Finset.sum_subset hsub (f := fun h : ℕ => A (h : ZMod (2*m)) *
        G x ((y : ZMod (2*m)) + (h : ZMod (2*m))))
      (fun h hh hn => by simp [hAz h hh hn])]
    apply Finset.sum_congr rfl
    intro h hh
    have hlt : y+h < 2*m := by
      have := Finset.mem_range.mp hy
      have := Finset.mem_range.mp hh
      omega
    rw [hA h hh, ← Nat.cast_add, Complex.ofReal_mul]
    simp only [G, ZMod.val_natCast_of_lt hlt]
    ring_nf
  have henergy := cyclic_energy_bound A G N M hG
  calc
    _ ≤ ∑ x ∈ range N, ∑ y : ZMod (2*m), ‖∑ h : ZMod (2*m), A h * G x (y+h)‖^2 := by
      apply Finset.sum_le_sum
      intro x _
      rw [sum_zmod_range]
      calc
        _ = ∑ y ∈ range m, ‖∑ h : ZMod (2*m), A h * G x ((y : ZMod (2*m))+h)‖^2 := by
          apply Finset.sum_congr rfl
          intro y hy
          rw [hcorr x y hy, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ ≤ M * ∑ h : ZMod (2*m), ‖A h‖^2 := henergy
    _ ≤ M * m := mul_le_mul_of_nonneg_left hsign hM
    _ = _ := by dsimp [M]; ring

end OMA.ChowlaFiniteFourier

open OMA.ChowlaFiniteFourier

open Finset Filter Topology

theorem block_fourier :
  ∀ (f g : ℕ → ℝ), (∀ i, |f i| ≤ 1) → (∀ i, |g i| ≤ 1) →
    ∀ (N m b : ℕ) (e : ℝ), 0 < m → m ≤ N → 0 ≤ e →
      (∀ α : ℝ, (∑ x ∈ range N, ‖∑ r ∈ range (2*m),
        (g (b+x+r+1) : ℂ) * Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖^2) ≤
          e * (m : ℝ)^2 * (N : ℝ)) →
      (∑ h ∈ range m, |∑ x ∈ range N, f (x+1) * g (b+x+h+1)|) ≤
        Real.sqrt e * (m : ℝ) * (N : ℝ) + (m : ℝ)^2 := by
  intro f g hf hg N m b e hm hmN he hSpectrum
  obtain ⟨a, ha, hSmoothing⟩ := exists_signs_shift_smoothing f g hf hg N m b hm hmN
  have hEnergy := energy_from_spectrum a g N m b e hm he ha hSpectrum
  have hBound := smoothed_le_of_energy (fun x y => f (x+y+1))
    (fun x y => ∑ h ∈ Finset.range m, a h * g (b+x+y+h+1)) N m e hm
    (fun x y => hf (x+y+1)) he hEnergy
  exact hSmoothing.trans (add_le_add hBound le_rfl)

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3

open Finset Filter Topology
open scoped ComplexConjugate


/-- The fixed-frequency short-interval estimate under a lower bound for the distance to character twists. -/
def H1 : Prop :=
  ∀ e : ℝ, 0 < e → ∃ K : ℝ, ∃ M : ℕ, ∀ᶠ X : ℕ in atTop,
    ∀ L : ℕ, M ≤ L → L ≤ X → ∀ f : ℕ → ℂ,
    (∀ n, ‖f n‖ ≤ 1) → (∀ a b, f (a*b) = f a * f b) →
    (∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log X) ^ (1/125 : ℝ) →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ X →
      K ≤ ∑ p ∈ (((Ioc 0 X).filter Nat.Prime) \ ((Ioc 0 ⌊Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))⌋₊).filter Nat.Prime)), (1 - (f p * conj (χ (p : ZMod q) * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ)) →
    ∀ α : ℝ, (∑ v ∈ range X, ‖∑ r ∈ range L,
      f (v+r+1) * Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖) ≤
      e * (L : ℝ) * (X : ℝ)

/-- Uniform lower bound for the real part of the twisted prime tail. -/
def H2 : Prop :=
  ∃ B : ℝ, ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q →
    (q : ℝ) ≤ (Real.log X) ^ (1/125 : ℝ) →
    ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ X →
      -B ≤ ∑ p ∈ (((Ioc 0 X).filter Nat.Prime) \ ((Ioc 0 ⌊Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))⌋₊).filter Nat.Prime)), (χ (p : ZMod q) * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)).re / (p : ℝ)

theorem spectrum_of_inputs (short : H1) (twists : H2) :
  ∀ e : ℝ, 0 < e → ∃ M : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ m : ℕ, M ≤ m → 0 < m → m*m ≤ N → ∀ b : ℕ, b ≤ N → ∀ α : ℝ,
      (∑ x ∈ range N, ‖∑ r ∈ range (2*m),
        (ArithmeticFunction.liouville (b+x+r+1) : ℂ) *
          Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖^2) ≤
        e * (m : ℝ)^2 * (N : ℝ) := by
  intro e he
  obtain ⟨K, M, hshort⟩ := short (e/8) (by positivity)
  obtain ⟨B, htw⟩ := twists
  have double_grows : Tendsto (fun N : ℕ => 2*N) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro a
    exact ⟨a, fun N hN => by omega⟩
  refine ⟨M, ?_⟩
  filter_upwards [double_grows.eventually hshort, double_grows.eventually htw,
    double_grows.eventually (ChowlaMertens.prime_tail_diverges (K+B))] with N hs ht hp
  intro m hm hmpos hmsq b hb α
  let f (n : ℕ) : ℂ := ArithmeticFunction.liouville n
  have hf (n : ℕ) : ‖f n‖ ≤ 1 := by
    by_cases hn : n = 0
    · simp [f, hn]
    · simp [f, ArithmeticFunction.liouville_apply hn]
  have hf_mul (a b : ℕ) : f (a*b) = f a * f b := by
    simp [f, ArithmeticFunction.liouville_apply_mul]
  have hmn : m ≤ N := (Nat.le_mul_self m).trans hmsq
  have corr := hs (2*m) (by omega) (by omega) f hf hf_mul
  have havg := corr (by
    intro q hq hqX χ t htX
    have hchar := ht q hq hqX χ t htX
    let S := ((Ioc 0 (2*N)).filter Nat.Prime) \
      ((Ioc 0 ⌊Real.exp ((Real.log ((2*N : ℕ) : ℝ)) ^ (3/4 : ℝ))⌋₊).filter Nat.Prime)
    let z (p : ℕ) : ℂ :=
      χ (p : ZMod q) * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)
    change K ≤ ∑ p ∈ S, (1 - (f p * conj (z p)).re) / (p : ℝ)
    have hadd : (∑ p ∈ S, (1 - (f p * conj (z p)).re) / (p : ℝ)) =
        (∑ p ∈ S, 1 / (p : ℝ)) + ∑ p ∈ S, (z p).re / (p : ℝ) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro p h
      have hprime := (mem_filter.mp (mem_sdiff.mp h).1).2
      have hfprime : f p = -1 := by
        simp [f, ArithmeticFunction.liouville_apply hprime.ne_zero,
          ArithmeticFunction.cardFactors_apply_prime hprime]
      rw [hfprime]
      simp [add_div]
    rw [hadd]
    change K+B ≤ ∑ p ∈ S, 1 / (p : ℝ) at hp
    change -B ≤ ∑ p ∈ S, (z p).re / (p : ℝ) at hchar
    linarith) α
  let W (v : ℕ) := ‖∑ r ∈ range (2*m),
    f (v+r+1) * Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖
  have hW (v : ℕ) : 0 ≤ W v := norm_nonneg _
  have hWL (v : ℕ) : W v ≤ 2*(m : ℝ) := by
    calc
      _ ≤ ∑ r ∈ range (2*m), ‖f (v+r+1) * Complex.exp
          ((2 * Real.pi * α * r : ℝ) * Complex.I)‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ range (2*m), (1:ℝ) := by
        apply sum_le_sum
        intro r _
        simpa only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] using hf (v+r+1)
      _ = _ := by simp
  change (∑ x ∈ range N, (W (b+x))^2) ≤ _
  have hshift : (∑ x ∈ range N, W (b+x)) ≤ ∑ x ∈ range (2*N), W x := by
    calc
      _ ≤ ∑ x ∈ range (b+N), W x := by
        rw [sum_range_add]
        exact le_add_of_nonneg_left (sum_nonneg fun x _ => hW x)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun x _ _ => hW x)
  have havg' : (∑ x ∈ range (2*N), W x) ≤ (e/8)*(2*(m:ℝ))*(2*(N:ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using havg
  calc
    _ ≤ ∑ x ∈ range N, (2*(m:ℝ))*W (b+x) := by
      apply sum_le_sum
      intro x _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hWL _) (hW _)
    _ = (2*(m:ℝ)) * ∑ x ∈ range N, W (b+x) := (mul_sum _ _ _).symm
    _ ≤ (2*(m:ℝ)) * ((e/8)*(2*(m:ℝ))*(2*(N:ℝ))) :=
      mul_le_mul_of_nonneg_left (hshift.trans havg') (by positivity)
    _ = _ := by ring


theorem sum_range_le_of_blocks (f : ℕ → ℝ) (H m : ℕ) {e : ℝ} (he : 0 ≤ e)
    (hm : 0 < m) (hbounded : ∀ i < H, f i ≤ 1)
    (hblock : ∀ b, b + m ≤ H → (∑ i ∈ range m, f (b + i)) ≤ m * e) :
    (∑ i ∈ range H, f i) ≤ H * e + m := by
  have hfull : ∀ q : ℕ, q * m ≤ H → (∑ i ∈ range (q * m), f i) ≤ (q * m : ℕ) * e := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro hq
      rw [Nat.succ_mul] at hq ⊢
      rw [sum_range_add, Nat.cast_add, add_mul]
      exact add_le_add (ih (by omega)) (hblock (q * m) hq)
  let q := H / m
  let r := H % m
  have hsplit : q * m + r = H := by
    dsimp [q, r]
    simpa only [Nat.mul_comm (H / m) m] using Nat.div_add_mod H m
  have hq : q * m ≤ H := by omega
  have htail : (∑ i ∈ range r, f (q * m + i)) ≤ r := by
    calc
      _ ≤ ∑ _i ∈ range r, (1 : ℝ) := sum_le_sum fun i hi =>
        hbounded _ (by have := mem_range.mp hi; omega)
      _ = _ := by simp
  have hqm : ((q * m : ℕ) : ℝ) * e ≤ (H : ℝ) * e := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq) he
  have hr : (r : ℝ) ≤ m := by exact_mod_cast (Nat.mod_lt H hm).le
  calc
    (∑ i ∈ range H, f i) = (∑ i ∈ range (q * m), f i) + ∑ i ∈ range r, f (q * m + i) := by
      rw [← hsplit, sum_range_add]
    _ ≤ _ := add_le_add ((hfull q hq).trans hqm) (htail.trans hr)

theorem average_tendsto_of_short_blocks (f : ℕ → ℕ → ℝ) (H : ℕ → ℕ)
    (hH : Tendsto H atTop atTop) (hHN : ∀ᶠ N in atTop, H N ≤ N)
    (hf : ∀ N i, 0 ≤ f N i ∧ f N i ≤ 1)
    (hblock : ∀ e : ℝ, 0 < e → ∃ M : ℕ, ∀ᶠ N in atTop,
      ∀ m : ℕ, M ≤ m → m * m ≤ N → ∀ b, b + m ≤ N →
        (∑ i ∈ range m, f N (b + i)) ≤ m * e) :
    Tendsto (fun N => (∑ i ∈ range (H N), f N i) / (H N : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨M, hsmall⟩ := hblock (e / 2) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (max (2 / e) 1)
  let L := max M K
  have hbig : ∀ᶠ N in atTop, L * L ≤ H N := hH.eventually_ge_atTop _
  filter_upwards [hbig, hHN, hsmall] with N hN hle hb
  let m := (H N).sqrt
  have hLm : L ≤ m := Nat.le_sqrt.mpr hN
  have hKpos : (0 : ℝ) < K := (zero_lt_one.trans_le (le_max_right _ _)).trans hK
  have hKle : K ≤ m := (le_max_right _ _).trans hLm
  have hm : 0 < m := (by exact_mod_cast hKpos : 0 < K).trans_le hKle
  have hmsq : m * m ≤ H N := Nat.sqrt_le _
  have hNat : 0 < H N := (Nat.mul_pos hm hm).trans_le hmsq
  have hhR : (0 : ℝ) < H N := by exact_mod_cast hNat
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hbound := sum_range_le_of_blocks (f N) (H N) m (by positivity : 0 ≤ e / 2) hm
    (fun i _ => (hf N i).2) (fun b h => hb m ((le_max_left _ _).trans hLm)
      (hmsq.trans hle) b (h.trans hle))
  have herr : (m : ℝ) / (H N : ℝ) < e / 2 := by
    have hKm : (K : ℝ) ≤ m := by exact_mod_cast hKle
    have hm₂ : 2 / e < (m : ℝ) := (lt_of_le_of_lt (le_max_left _ _) hK).trans_le hKm
    have hsqR : (m : ℝ) * m ≤ H N := by exact_mod_cast hmsq
    calc
      (m : ℝ) / (H N : ℝ) ≤ (m : ℝ) / ((m : ℝ) * m) :=
        div_le_div_of_nonneg_left hmR.le (by positivity) hsqR
      _ = 1 / (m : ℝ) := by field_simp
      _ < e / 2 := by
        have hh := (div_lt_iff₀ he).mp hm₂
        apply (div_lt_iff₀ hmR).mpr
        linarith
  have havg := div_le_div_of_nonneg_right hbound hhR.le
  have hmain : (H N : ℝ) * (e / 2) / (H N : ℝ) = e / 2 := by field_simp
  rw [add_div, hmain] at havg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
    (sum_nonneg fun i _ => (hf N i).1) hhR.le)]
  linarith

private theorem abs_liouville_le_one (n : ℕ) : |(ArithmeticFunction.liouville n : ℝ)| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [ArithmeticFunction.liouville_apply hn]
    norm_cast
    simp

private theorem sum_Icc_one_eq_range (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Icc 1 n, f i) = ∑ i ∈ range n, f (i + 1) := by
  rw [show Icc 1 n = Ico 1 (n + 1) by ext i; simp, Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

theorem uniform_of_spectrum (hshort :
  ∀ e : ℝ, 0 < e → ∃ M : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ m : ℕ, M ≤ m → 0 < m → m*m ≤ N → ∀ b : ℕ, b ≤ N → ∀ α : ℝ,
      (∑ x ∈ range N, ‖∑ r ∈ range (2*m),
        (ArithmeticFunction.liouville (b+x+r+1) : ℂ) *
          Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖^2) ≤
        e * (m : ℝ)^2 * (N : ℝ)) :
  ∀ H : ℕ → ℕ, Tendsto H atTop atTop → (∀ᶠ N : ℕ in atTop, H N ≤ N) →
  Tendsto
    (fun N : ℕ ↦
      (∑ h ∈ Finset.Icc 1 (H N),
        |∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h) : ℝ)| /
            (N : ℝ)) / (H N : ℝ))
    atTop (𝓝 0) := by
  intro H hH hHN
  let g (i : ℕ) : ℝ := ArithmeticFunction.liouville i
  let f (N i : ℕ) : ℝ :=
    |∑ x ∈ range N, g (x+1) * g (x+i+2)| / (N : ℝ)
  have hg : ∀ i, |g i| ≤ 1 := abs_liouville_le_one
  have hf (N i : ℕ) : 0 ≤ f N i ∧ f N i ≤ 1 := by
    refine ⟨div_nonneg (abs_nonneg _) (by positivity), ?_⟩
    by_cases hN : N = 0
    · simp [hN, f]
    have hNR : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    apply (div_le_one hNR).mpr
    calc
      _ ≤ ∑ x ∈ range N, |g (x+1) * g (x+i+2)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ range N, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        rw [abs_mul]
        exact mul_le_one₀ (hg _) (abs_nonneg _) (hg _)
      _ = _ := by simp
  have ht := average_tendsto_of_short_blocks f H hH hHN hf
  have hblock : ∀ e : ℝ, 0 < e → ∃ M : ℕ, ∀ᶠ N in atTop,
      ∀ m : ℕ, M ≤ m → m*m ≤ N → ∀ b, b+m ≤ N →
        (∑ i ∈ range m, f N (b+i)) ≤ m*e := by
    intro e he
    obtain ⟨M, hM⟩ := hshort ((e/2)^2) (by positivity)
    obtain ⟨K, hK⟩ := exists_nat_gt (max (2/e) 1)
    refine ⟨max M K, ?_⟩
    filter_upwards [hM] with N hN
    intro m hKm hsq b hb
    have hKpos : (0 : ℝ) < K := (zero_lt_one.trans_le (le_max_right _ _)).trans hK
    have hkm : K ≤ m := (le_max_right _ _).trans hKm
    have hm : 0 < m := (by exact_mod_cast hKpos : 0 < K).trans_le hkm
    have hmN : m ≤ N := (Nat.le_mul_of_pos_right _ hm).trans hsq
    have hNr : (0 : ℝ) < N := by exact_mod_cast hm.trans_le hmN
    have hMle : M ≤ m := (le_max_left _ _).trans hKm
    have henergy := hN m hMle hm hsq (b+1) (by omega)
    have hs := block_fourier g g hg hg N m (b+1) ((e/2)^2) hm hmN (sq_nonneg _)
      (fun α => by simpa [g] using henergy α)
    rw [Real.sqrt_sq (by positivity : 0 ≤ e/2)] at hs
    have hsum : (∑ i ∈ range m, f N (b+i)) =
        (∑ i ∈ range m, |∑ x ∈ range N, g (x+1) * g (b+1+x+i+1)|) / (N : ℝ) := by
      rw [Finset.sum_div]
      simp [f, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    have hMr : (K : ℝ) ≤ m := by exact_mod_cast hkm
    have hl : 2/e < (m : ℝ) := (lt_of_le_of_lt (le_max_left _ _) hK).trans_le hMr
    have hhalf : (1 : ℝ) ≤ (m : ℝ) * (e/2) := by
      linarith [(div_lt_iff₀ he).mp hl]
    have hmR : 0 ≤ (m : ℝ) := by positivity
    have hsqR : (m : ℝ) * m ≤ N := by exact_mod_cast hsq
    have hscale : (m : ℝ) ≤ (N : ℝ) * (e/2) := calc
      (m : ℝ) ≤ (m : ℝ) * ((m : ℝ) * (e/2)) := le_mul_of_one_le_right hmR hhalf
      _ = ((m : ℝ) * m) * (e/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsqR (by positivity)
    rw [hsum]
    apply (div_le_iff₀ hNr).mpr
    nlinarith [mul_le_mul_of_nonneg_left hscale hmR]
  convert ht hblock using 1
  ext N
  simp only [sum_Icc_one_eq_range]
  simp [f, g, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem diagonal :
  ∀ g : ℕ → ℕ → ℝ,
  (∀ H : ℕ → ℕ, Tendsto H atTop atTop → (∀ᶠ N : ℕ in atTop, H N ≤ N) →
    Tendsto (fun N : ℕ ↦ g (H N) N) atTop (𝓝 0)) →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop, ∀ᶠ N : ℕ in atTop, g H N < ε := by
  intro g hg ε hε
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  have h1 : ∀ A : ℕ, ∃ H ≥ A, ∀ B : ℕ, ∃ N ≥ B, ε ≤ g H N := by
    intro A
    obtain ⟨H, hHA, hH⟩ := (Filter.frequently_atTop.mp hcon) A
    refine ⟨H, hHA, fun B => ?_⟩
    rw [Filter.not_eventually] at hH
    obtain ⟨N, hNB, hN⟩ := (Filter.frequently_atTop.mp hH) B
    exact ⟨N, hNB, not_lt.mp hN⟩
  choose a ha hN using h1
  choose n hnB hnε using hN
  let Ns : ℕ → ℕ := fun j => Nat.rec (motive := fun _ => ℕ) (n 0 (a 0)) (fun j Nj => n (j + 1) (max (Nj + 1) (a (j + 1)))) j
  have hNsS : ∀ j, Ns (j + 1) = n (j + 1) (max (Ns j + 1) (a (j + 1))) := fun j => rfl
  have hmono : StrictMono Ns := strictMono_nat_of_lt_succ (fun j => by
    rw [hNsS]
    have := hnB (j + 1) (max (Ns j + 1) (a (j + 1)))
    omega)
  have haN : ∀ j, a j ≤ Ns j := by
    intro j
    cases j with
    | zero => exact hnB 0 (a 0)
    | succ j =>
      rw [hNsS]
      have := hnB (j + 1) (max (Ns j + 1) (a (j + 1)))
      omega
  have hgN : ∀ j, ε ≤ g (a j) (Ns j) := by
    intro j
    cases j with
    | zero => exact hnε 0 (a 0)
    | succ j =>
      rw [hNsS]
      exact hnε _ _
  have hjle : ∀ j, j ≤ Ns j := hmono.id_le
  let J : ℕ → ℕ := fun N : ℕ => @Nat.findGreatest (fun j : ℕ => Ns j ≤ N) (fun j => Nat.decLe (Ns j) N) N
  have hJge : ∀ j N : ℕ, Ns j ≤ N → j ≤ J N := fun j N h =>
    @Nat.le_findGreatest j (fun i : ℕ => Ns i ≤ N) (fun i => Nat.decLe (Ns i) N) N ((hjle j).trans h) h
  have hJspec : ∀ N : ℕ, Ns 0 ≤ N → Ns (J N) ≤ N := by
    intro N h
    exact @Nat.findGreatest_spec 0 (fun j : ℕ => Ns j ≤ N) (fun j => Nat.decLe (Ns j) N) N
      (Nat.zero_le N) h
  have hJeq : ∀ j, J (Ns j) = j := by
    intro j
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      have h2 := hJspec (Ns j) (hmono.monotone (Nat.zero_le j))
      have h3 := hmono hlt
      omega
    · exact hJge j (Ns j) le_rfl
  have hHt : Tendsto (fun N => a (J N)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨Ns b, fun N hN => le_trans (hJge b N hN) (ha (J N))⟩
  have hHle : ∀ᶠ N in atTop, a (J N) ≤ N := by
    filter_upwards [eventually_ge_atTop (Ns 0)] with N hN
    exact (haN (J N)).trans (hJspec N hN)
  have hT := hg (fun N => a (J N)) hHt hHle
  have hev := hT.eventually (gt_mem_nhds hε)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  have h4 : g (a (J (Ns M))) (Ns M) < ε := hM (Ns M) (hjle M)
  rw [hJeq] at h4
  exact absurd (hgN M) (not_le.mpr h4)

theorem main : H1 → H2 → type_of% @ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point := by
  intro short twists
  exact diagonal _ (uniform_of_spectrum (spectrum_of_inputs short twists))

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3
