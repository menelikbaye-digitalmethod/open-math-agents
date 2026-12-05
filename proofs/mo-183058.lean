import OMAStatements.S_mo_183058
import Mathlib

/-!
# MO 183058: summability of moment ratios for a density bounded above and below

AI-assisted (Claude). Credit @timlantin.
Source: MathOverflow question 183058.

Proof: the numerator is the integral of x^(2k) (1-x)^2 w, which lies between 0 and
C * 2/((2k+1)(2k+2)(2k+3)); the denominator is at least c/(2k+2). Hence each term is
nonnegative and at most (2C/c)/(k+1)^2, and the series converges by comparison.
-/

open MeasureTheory Set

namespace OMA.P183058

lemma mom_bounds (w : ℝ → ℝ) (c C : ℝ)
    (hw : ∀ x ∈ Set.Icc (0 : ℝ) 1, c ≤ w x ∧ w x ≤ C)
    (hi : IntervalIntegrable w MeasureTheory.volume 0 1)
    (f : ℝ → ℝ) (hf : Continuous f) (hf0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) :
    c * (∫ x in (0 : ℝ)..1, f x) ≤ (∫ x in (0 : ℝ)..1, f x * w x) ∧
      (∫ x in (0 : ℝ)..1, f x * w x) ≤ C * (∫ x in (0 : ℝ)..1, f x) := by
  have hfi : IntervalIntegrable f MeasureTheory.volume 0 1 := hf.intervalIntegrable _ _
  have hfw : IntervalIntegrable (fun x => f x * w x) MeasureTheory.volume 0 1 :=
    hi.continuousOn_mul hf.continuousOn
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one (hfi.const_mul c) hfw
    intro x hx
    have h1 := hw x hx
    have h2 := hf0 x hx
    nlinarith
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one hfw (hfi.const_mul C)
    intro x hx
    have h1 := hw x hx
    have h2 := hf0 x hx
    nlinarith

lemma int_pow (n : ℕ) : (∫ x in (0 : ℝ)..1, x ^ n) = 1 / ((n : ℝ) + 1) := by
  rw [integral_pow]
  simp

lemma main_aux (w : ℝ → ℝ) (c C : ℝ) (hc : 0 < c)
    (hw : ∀ x ∈ Set.Icc (0 : ℝ) 1, c ≤ w x ∧ w x ≤ C)
    (hi : IntervalIntegrable w MeasureTheory.volume 0 1) (k : ℕ) :
    0 ≤ ((∫ x in (0 : ℝ)..1, x ^ (2*k) * w x) - 2 * (∫ x in (0 : ℝ)..1, x ^ (2*k+1) * w x)
        + (∫ x in (0 : ℝ)..1, x ^ (2*k+2) * w x)) / (∫ x in (0 : ℝ)..1, x ^ (2*k+1) * w x) ∧
    ((∫ x in (0 : ℝ)..1, x ^ (2*k) * w x) - 2 * (∫ x in (0 : ℝ)..1, x ^ (2*k+1) * w x)
        + (∫ x in (0 : ℝ)..1, x ^ (2*k+2) * w x)) / (∫ x in (0 : ℝ)..1, x ^ (2*k+1) * w x)
      ≤ (2 * C / c) * (1 / ((k : ℝ) + 1) ^ 2) := by
  have hcC : c ≤ C := le_trans (hw 0 (by simp)).1 (hw 0 (by simp)).2
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hint : ∀ n : ℕ, IntervalIntegrable (fun x : ℝ => x ^ n * w x) MeasureTheory.volume 0 1 :=
    fun n => hi.continuousOn_mul (continuous_pow n).continuousOn
  have hpi : ∀ n : ℕ, IntervalIntegrable (fun x : ℝ => x ^ n) MeasureTheory.volume 0 1 :=
    fun n => (continuous_pow n).intervalIntegrable _ _
  -- denominator
  have hD := (mom_bounds w c C hw hi (fun x => x ^ (2*k+1)) (continuous_pow _)
    (fun x hx => pow_nonneg hx.1 _)).1
  rw [int_pow] at hD
  push_cast at hD
  -- numerator
  have hN := mom_bounds w c C hw hi (fun x => x ^ (2*k) - 2 * x ^ (2*k+1) + x ^ (2*k+2))
    (by fun_prop)
    (fun x hx => by
      have : x ^ (2*k) - 2 * x ^ (2*k+1) + x ^ (2*k+2) = x ^ (2*k) * (1 - x) ^ 2 := by ring
      rw [this]
      exact mul_nonneg (pow_nonneg hx.1 _) (sq_nonneg _))
  have e1 : (∫ x in (0 : ℝ)..1, (x ^ (2*k) - 2 * x ^ (2*k+1) + x ^ (2*k+2)) * w x)
      = (∫ x in (0 : ℝ)..1, x ^ (2*k) * w x) - 2 * (∫ x in (0 : ℝ)..1, x ^ (2*k+1) * w x)
        + (∫ x in (0 : ℝ)..1, x ^ (2*k+2) * w x) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hint _) ((hint _).const_mul 2),
      ← intervalIntegral.integral_add ((hint _).sub ((hint _).const_mul 2)) (hint _)]
    congr 1
    funext x
    ring
  have e2 : (∫ x in (0 : ℝ)..1, (x ^ (2*k) - 2 * x ^ (2*k+1) + x ^ (2*k+2)))
      = 2 / ((2 * (k : ℝ) + 1) * (2 * k + 2) * (2 * k + 3)) := by
    rw [intervalIntegral.integral_add ((hpi _).sub ((hpi _).const_mul 2)) (hpi _),
      intervalIntegral.integral_sub (hpi _) ((hpi _).const_mul 2),
      intervalIntegral.integral_const_mul, int_pow, int_pow, int_pow]
    push_cast
    field_simp
    ring
  rw [e1, e2] at hN
  obtain ⟨hN1, hN2⟩ := hN
  set N := (∫ x in (0 : ℝ)..1, x ^ (2*k) * w x) - 2 * (∫ x in (0 : ℝ)..1, x ^ (2*k+1) * w x)
        + (∫ x in (0 : ℝ)..1, x ^ (2*k+2) * w x) with hNdef
  set D := (∫ x in (0 : ℝ)..1, x ^ (2*k+1) * w x) with hDdef
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hN0 : 0 ≤ N := le_trans (by positivity) hN1
  refine ⟨div_nonneg hN0 hDpos.le, ?_⟩
  rw [div_le_iff₀ hDpos]
  have h3 : (2 * C / c) * (1 / ((k : ℝ) + 1) ^ 2) * (c * (1 / (2 * (k : ℝ) + 1 + 1)))
      ≤ (2 * C / c) * (1 / ((k : ℝ) + 1) ^ 2) * D :=
    mul_le_mul_of_nonneg_left hD (by positivity)
  refine le_trans hN2 (le_trans ?_ h3)
  have e3 : (2 * C / c) * (1 / ((k : ℝ) + 1) ^ 2) * (c * (1 / (2 * (k : ℝ) + 1 + 1)))
      = C * (2 / (((k : ℝ) + 1) ^ 2 * (2 * k + 2))) := by
    field_simp
    ring
  rw [e3]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  nlinarith

end OMA.P183058

theorem OMA.solution : type_of% @OMA.S_mo_183058.main := by
  intro w c C hc hw hi _
  have hs : Summable (fun k : ℕ => (2 * C / c) * (1 / ((k : ℝ) + 1) ^ 2)) := by
    apply Summable.mul_left
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    simpa using h
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hs
  · exact (OMA.P183058.main_aux w c C hc hw hi k).1
  · exact (OMA.P183058.main_aux w c C hc hw hi k).2
