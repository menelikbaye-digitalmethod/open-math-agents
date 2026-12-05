import FormalConjectures.Wikipedia.SkewesNumber
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev

/-!
# Reduction of the no-crossover conjecture below `exp 727.95132`

Abel summation expresses the change in the prime-counting discrepancy above the
initial range in terms of the endpoint and integrated errors of Chebyshev's theta.
-/

-- Reduction SkewesNumber.skewes_number.variants.no_crossover_below_known_region.R1 of Skewes's Number and Sign Changes of $\pi(x) - \operatorname{li}(x)$ — no crossover below known region
-- Credit: @UCHAkerman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1

open Real MeasureTheory
open scoped Interval

private lemma log_pos_of_mem {a b t : ℝ} (ha : 1 < a) (ht : t ∈ Set.Icc a b) :
    0 < log t :=
  Real.log_pos (ha.trans_le ht.1)

private lemma inv_log_integrable {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / log t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  intro t ht
  exact (continuousAt_const.div (Real.continuousAt_log (by linarith [ht.1]))
    (log_pos_of_mem ha ht).ne').continuousWithinAt

private lemma li_diff {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    logIntegral b - logIntegral a = ∫ t in a..b, 1 / log t := by
  unfold logIntegral
  rw [add_sub_add_left_eq_sub]
  exact intervalIntegral.integral_interval_sub_left
    (inv_log_integrable (by norm_num) (ha.trans hab)) (inv_log_integrable (by norm_num) ha)

private lemma li_mono {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    logIntegral a ≤ logIntegral b := by
  apply sub_nonneg.mp
  rw [li_diff ha hab]
  exact intervalIntegral.integral_nonneg hab fun t ht =>
    div_nonneg zero_le_one (log_pos_of_mem (by linarith) ht).le

private noncomputable def primeLog (n : ℕ) : ℝ := if n.Prime then log n else 0

private lemma theta_sum (t : ℝ) :
    (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLog k) = Chebyshev.theta t := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  rfl

private lemma prime_count_sum (n : ℕ) :
    (∑ k ∈ Finset.Icc 0 n, (1 / log k) * primeLog k) = (Nat.primeCounting n : ℝ) := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_zero]
  rw [Finset.sum_congr rfl (g := fun k : ℕ => if k.Prime then (1 : ℝ) else 0)]
  · rw [← Finset.sum_filter]
    simp
  · intro k _
    by_cases hk : k.Prime
    · have hlog : log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
      simp [primeLog, hk, hlog]
    · simp [primeLog, hk]

private lemma hasDerivAt_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ => 1 / log x) (-(1 / (t * log t ^ 2))) t := by
  have ht₀ : t ≠ 0 := by linarith
  have hlog := (Real.log_pos ht).ne'
  change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) / log) (-(1 / (t * log t ^ 2))) t
  convert (hasDerivAt_const t (1 : ℝ)).div (Real.hasDerivAt_log ht₀) hlog using 1 <;>
    first | rfl | simp [div_eq_mul_inv, mul_inv_rev, mul_comm]

private lemma chebyshev_discrepancy {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (Nat.primeCounting b : ℝ) - (Nat.primeCounting a : ℝ) -
        (logIntegral b - logIntegral a) =
      (Chebyshev.theta b - b) / log b - (Chebyshev.theta a - a) / log a +
        ∫ t in (a : ℝ)..b, (Chebyshev.theta t - t) / (t * log t ^ 2) := by
  have ha₂ : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have ht₁ {t : ℝ} (ht : t ∈ Set.Icc (a : ℝ) b) : 1 < t := by linarith [ht.1]
  let kernel : ℝ → ℝ := fun t => 1 / (t * log t ^ 2)
  have hk : ContinuousOn kernel (Set.Icc (a : ℝ) b) := by
    intro t ht
    have ht₀ : t ≠ 0 := by linarith [ht₁ ht]
    have hlog := (Real.log_pos (ht₁ ht)).ne'
    exact (continuousAt_const.div
      (continuousAt_id.mul ((Real.continuousAt_log ht₀).pow 2))
      (mul_ne_zero ht₀ (pow_ne_zero _ hlog))).continuousWithinAt
  have hderiv : Set.EqOn (deriv (fun t : ℝ => 1 / log t)) (fun t => -kernel t)
      (Set.Icc (a : ℝ) b) := fun _ ht => (hasDerivAt_inv_log (ht₁ ht)).deriv
  have hkOn : IntegrableOn kernel (Set.Icc (a : ℝ) b) :=
    hk.integrableOn_compact isCompact_Icc
  have hθOn : IntegrableOn (fun t => kernel t * Chebyshev.theta t) (Set.Icc (a : ℝ) b) := by
    simpa only [theta_sum] using
      (integrableOn_mul_sum_Icc primeLog (m := 0) (Nat.cast_nonneg a) hkOn)
  have hθ := (intervalIntegrable_iff_integrableOn_Icc_of_le habR).2 hθOn
  have hlinear : IntervalIntegrable (fun t => kernel t * t) volume (a : ℝ) b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le habR]
    exact hk.mul continuousOn_id
  have hAbel := sum_mul_eq_sub_sub_integral_mul' (f := fun t : ℝ => 1 / log t)
    primeLog hab (fun _ ht => (hasDerivAt_inv_log (ht₁ ht)).differentiableAt)
    (hkOn.neg.congr_fun hderiv.symm measurableSet_Icc)
  have hunion : Finset.Icc 0 b \ Finset.Icc 0 a = Finset.Ioc a b := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc, zero_le, true_and]
    omega
  have hcount := Finset.sum_sdiff (f := fun k : ℕ => (1 / log k) * primeLog k)
    (Finset.Icc_subset_Icc (le_rfl : (0 : ℕ) ≤ 0) hab)
  rw [hunion, prime_count_sum, prime_count_sum] at hcount
  have hθnat (n : ℕ) : (∑ k ∈ Finset.Icc 0 n, primeLog k) = Chebyshev.theta n := by
    simpa only [Nat.floor_natCast] using theta_sum (n : ℝ)
  simp only [hθnat, ← Chebyshev.theta_eq_theta_coe_floor] at hAbel
  have hAbelIntegral :
      (∫ t in Set.Ioc (a : ℝ) b, deriv (fun x : ℝ => 1 / log x) t * Chebyshev.theta t) =
        -(∫ t in (a : ℝ)..b, kernel t * Chebyshev.theta t) := by
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le habR]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [hderiv (Set.Ioc_subset_Icc_self ht), neg_mul]
  rw [hAbelIntegral] at hAbel
  have hFTC : (∫ t in (a : ℝ)..b, (1 / log t - kernel t * t)) =
      b * (1 / log b) - a * (1 / log a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t * (1 / log t))
    · intro t ht
      rw [Set.uIcc_of_le habR] at ht
      convert (hasDerivAt_id t).mul (hasDerivAt_inv_log (ht₁ ht)) using 1 <;>
        first | rfl | (simp only [id_eq, kernel]; ring)
    · exact (inv_log_integrable (by linarith) habR).sub hlinear
  rw [intervalIntegral.integral_sub (inv_log_integrable (by linarith) habR) hlinear,
    ← li_diff ha₂ habR] at hFTC
  have hcombine : (∫ t in (a : ℝ)..b, (Chebyshev.theta t - t) / (t * log t ^ 2)) =
      (∫ t in (a : ℝ)..b, kernel t * Chebyshev.theta t) -
        ∫ t in (a : ℝ)..b, kernel t * t := by
    rw [← intervalIntegral.integral_sub hθ hlinear]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [kernel, div_eq_mul_inv, one_mul]
    ring
  rw [hcombine]
  linear_combination hAbel - hFTC - hcount

/-- No crossover in the established range up to 10^19. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 10 ^ 19 → (Nat.primeCounting n : ℝ) ≤ logIntegral n

/-- Above 10^19, bound the endpoint and integrated errors in Chebyshev's theta function
at primes by the logarithmic integral's lead at the cutoff. -/
def H2 : Prop :=
  let B : ℕ := 10 ^ 19
  ∀ p : ℕ, p.Prime → B < p → (p : ℝ) < exp (72795132 / 100000) →
    (Chebyshev.theta p - p) / log p - (Chebyshev.theta B - B) / log B +
      (∫ t in (B : ℝ)..p, (Chebyshev.theta t - t) / (t * log t ^ 2)) ≤
        logIntegral B - (Nat.primeCounting B : ℝ)

theorem main : H1 → H2 →
    type_of% @SkewesNumber.skewes_number.variants.no_crossover_below_known_region := by
  intro hSmall hTheta n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn hcap
    by_cases hSmallRange : n + 1 ≤ 10 ^ 19
    · exact hSmall _ hn hSmallRange
    by_cases hp : (n + 1).Prime
    · have h := hTheta (n + 1) hp (by omega) hcap
      rw [← chebyshev_discrepancy (by norm_num) (by omega)] at h
      linarith
    · have hn₂ : 2 ≤ n := by omega
      have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      have hpi : Nat.primeCounting (n + 1) = Nat.primeCounting n := by
        have h := Nat.count_succ Nat.Prime (n + 1)
        simpa only [Nat.primeCounting, Nat.primeCounting', hp, if_false, add_zero] using h
      rw [hpi]
      exact (ih hn₂ (hle.trans_lt hcap)).trans (li_mono (by exact_mod_cast hn₂) hle)

end OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1
