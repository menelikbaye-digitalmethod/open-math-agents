import OMAReductions.R_oeis_a228456_R1
import Mathlib

/-! The Gram determinant, moment representation and Chebyshev inner product are
from the merged proofs/oeis-a228456.lean by Daniel Whorlow (@draonbioetl),
with the Gram and Chebyshev formalization of @rodolfoquint.
We bound the translated disk density by integrating over a short angular
interval. A pair of adjacent sine frequencies gives a uniform lower bound
for every monic polynomial with weight 9-x.
-/

namespace OMA_A228456_Part2

open Filter Topology Matrix

private lemma continuous_poly_eval (p : Polynomial ℝ) : Continuous (fun x : ℝ => p.eval x) :=
  p.continuous

private abbrev b_seq := OMA.S_oeis_a228456.b

private abbrev a_seq := OMA.S_oeis_a228456.a

/-! ### Section 1: 2D Iterated Integral Representation of b(m) -/

private noncomputable def kern (φ θ : ℝ) : ℝ :=
  1 + 4 * Real.cos φ ^ 2 + 4 * Real.cos φ * Real.cos θ

private lemma kern_nonneg (φ θ : ℝ) : 0 ≤ kern φ θ := by
  have h1 : kern φ θ =
      (1 + 2 * Real.cos φ * Real.cos θ) ^ 2 + (2 * Real.cos φ * Real.sin θ) ^ 2 := by
    unfold kern
    have hcs := Real.sin_sq_add_cos_sq θ
    nlinarith
  rw [h1]
  positivity

private lemma kern_le_nine (φ θ : ℝ) : kern φ θ ≤ 9 := by
  unfold kern
  have h1 : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
  have h2 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have h1' : -1 ≤ Real.cos φ ∧ Real.cos φ ≤ 1 := abs_le.mp h1
  have h2' : -1 ≤ Real.cos θ ∧ Real.cos θ ≤ 1 := abs_le.mp h2
  nlinarith

private lemma continuous_kern : Continuous (fun p : ℝ × ℝ => kern p.1 p.2) := by
  unfold kern
  fun_prop

private noncomputable def exp2D (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi ^ 2) *
    ∫ φ in (0 : ℝ)..Real.pi,
      (∫ θ in (-Real.pi)..Real.pi, g (kern φ θ)) * Real.sin φ ^ 2

private lemma integral_exp_I_int_mul (n : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, ↓reduceIte, Complex.real_smul]
    push_cast
    ring
  · simp only [hn, ↓reduceIte]
    have hne : Complex.I * (n : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    set c : ℂ := Complex.I * (n : ℂ)
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (c * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * (θ : ℂ)) * c) θ := h1.cexp
      have h3 := h2.div_const c
      simpa [mul_div_cancel_right₀ _ hne] using h3
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ)))
        MeasureTheory.volume (-Real.pi) Real.pi := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff : c * (Real.pi : ℂ) =
          c * ((-Real.pi : ℝ) : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [c, Complex.ofReal_neg]
        ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, sub_self]

private lemma inner_integral_pow (r : ℝ) (m : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, (1 + r ^ 2 + 2 * r * Real.cos θ) ^ m =
      2 * Real.pi * ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) ^ 2 * r ^ (2 * k)) := by
  have hC :
      ∫ θ in (-Real.pi)..Real.pi,
        (((1 + r ^ 2 + 2 * r * Real.cos θ) ^ m : ℝ) : ℂ) =
      ((2 * Real.pi * ∑ k ∈ Finset.range (m + 1),
        ((m.choose k : ℝ) ^ 2 * r ^ (2 * k)) : ℝ) : ℂ) := by
    have hfun : ∀ θ : ℝ,
        (((1 + r ^ 2 + 2 * r * Real.cos θ) ^ m : ℝ) : ℂ) =
        ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
          ((m.choose j : ℂ) * (m.choose k : ℂ) * (r : ℂ) ^ (j + k)) *
            Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      intro θ
      have hbase : ((1 + r ^ 2 + 2 * r * Real.cos θ : ℝ) : ℂ) =
          (1 + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          (1 + (r : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))) := by
        have hsum : Complex.exp (Complex.I * (θ : ℂ)) +
            Complex.exp (-(Complex.I * (θ : ℂ))) = 2 * (Real.cos θ : ℂ) := by
          have h1 : Complex.exp (Complex.I * (θ : ℂ)) =
              (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
            rw [mul_comm, Complex.exp_mul_I]
            simp [Complex.ofReal_cos, Complex.ofReal_sin]
          have h2 : Complex.exp (-(Complex.I * (θ : ℂ))) =
              (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
            have : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [this, Complex.exp_mul_I]
            simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
          rw [h1, h2]
          ring
        have hprod : Complex.exp (Complex.I * (θ : ℂ)) *
            Complex.exp (-(Complex.I * (θ : ℂ))) = 1 := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        rw [Complex.ofReal_cos] at hsum
        push_cast
        linear_combination -(r : ℂ) * hsum - (r : ℂ) ^ 2 * hprod
      rw [Complex.ofReal_pow, hbase, mul_pow]
      rw [add_comm (1 : ℂ) _, add_pow, add_comm (1 : ℂ) _, add_pow]
      simp only [one_pow, mul_one]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hexp :
          Complex.exp (Complex.I * (θ : ℂ)) ^ j *
          Complex.exp (-(Complex.I * (θ : ℂ))) ^ k =
          Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [mul_pow, mul_pow]
      linear_combination ((r : ℂ) ^ j * (r : ℂ) ^ k * (m.choose j : ℂ) * (m.choose k : ℂ)) * hexp
        + (m.choose j : ℂ) * (m.choose k : ℂ) *
            Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            (pow_add (r : ℂ) j k).symm
    simp_rw [hfun]
    rw [intervalIntegral.integral_finsetSum]
    swap
    · intro j _
      apply Continuous.intervalIntegrable
      fun_prop
    have hstep : ∀ j ∈ Finset.range (m + 1),
        ∫ θ in (-Real.pi)..Real.pi,
          ∑ k ∈ Finset.range (m + 1),
            ((m.choose j : ℂ) * (m.choose k : ℂ) * (r : ℂ) ^ (j + k)) *
              Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
        (2 * Real.pi : ℂ) * ((m.choose j : ℂ) ^ 2 * (r : ℂ) ^ (2 * j)) := by
      intro j hj
      rw [intervalIntegral.integral_finsetSum]
      swap
      · intro k _
        apply Continuous.intervalIntegrable
        fun_prop
      simp_rw [intervalIntegral.integral_const_mul, integral_exp_I_int_mul]
      have hite : ∀ k ∈ Finset.range (m + 1),
          ((m.choose j : ℂ) * (m.choose k : ℂ) * (r : ℂ) ^ (j + k)) *
            (if (j : ℤ) - (k : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) =
          if k = j then (2 * Real.pi : ℂ) * ((m.choose j : ℂ) ^ 2 * (r : ℂ) ^ (2 * j)) else 0 := by
        intro k _
        by_cases hkj : k = j
        · subst hkj
          simp only [sub_self, ↓reduceIte]
          rw [two_mul]
          ring
        · have hsub : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
          simp [hkj, hsub]
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' _ _ _]
      simp [hj]
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
    push_cast
    rfl
  rw [intervalIntegral.integral_ofReal] at hC
  exact Complex.ofReal_injective hC

private lemma outer_integral_cos_pow (k : ℕ) :
    ∫ φ in (0 : ℝ)..Real.pi, (2 * Real.cos φ) ^ (2 * k) =
      Real.pi * ((2 * k).choose k : ℝ) := by
  have hsymm :
      ∫ φ in (-Real.pi)..Real.pi, (2 * Real.cos φ) ^ (2 * k) =
        2 * ∫ φ in (0 : ℝ)..Real.pi, (2 * Real.cos φ) ^ (2 * k) := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (μ := MeasureTheory.volume)
      (f := fun φ : ℝ => (2 * Real.cos φ) ^ (2 * k))
      (a := -Real.pi) (b := 0) (c := Real.pi)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
    rw [hsplit]
    have hneg : ∫ φ in (-Real.pi)..0, (2 * Real.cos φ) ^ (2 * k) =
        ∫ φ in (0 : ℝ)..Real.pi, (2 * Real.cos φ) ^ (2 * k) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (f := fun φ : ℝ => (2 * Real.cos φ) ^ (2 * k)) (a := 0) (b := Real.pi)
      simpa [Real.cos_neg] using hcomp.symm
    linarith
  have hfull :
      ∫ φ in (-Real.pi)..Real.pi, (2 * Real.cos φ) ^ (2 * k) =
        2 * Real.pi * ((2 * k).choose k : ℝ) := by
    have hC :
        ∫ φ in (-Real.pi)..Real.pi, (((2 * Real.cos φ) ^ (2 * k) : ℝ) : ℂ) =
          ((2 * Real.pi * ((2 * k).choose k : ℝ) : ℝ) : ℂ) := by
      have hfun : ∀ φ : ℝ,
          (((2 * Real.cos φ) ^ (2 * k) : ℝ) : ℂ) =
          ∑ j ∈ Finset.range (2 * k + 1),
            ((2 * k).choose j : ℂ) *
              Complex.exp (Complex.I * ((2 * (j : ℤ) - 2 * (k : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
        intro φ
        have hbase : ((2 * Real.cos φ : ℝ) : ℂ) =
            Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-(Complex.I * (φ : ℂ))) := by
          have h1 : Complex.exp (Complex.I * (φ : ℂ)) =
              (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
            rw [mul_comm, Complex.exp_mul_I]
            simp [Complex.ofReal_cos, Complex.ofReal_sin]
          have h2 : Complex.exp (-(Complex.I * (φ : ℂ))) =
              (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
            have : -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [this, Complex.exp_mul_I]
            simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
          rw [h1, h2]
          push_cast
          ring
        rw [Complex.ofReal_pow, hbase, add_pow]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjle : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hexp :
            Complex.exp (Complex.I * (φ : ℂ)) ^ j *
            Complex.exp (-(Complex.I * (φ : ℂ))) ^ (2 * k - j) =
            Complex.exp (Complex.I * ((2 * (j : ℤ) - 2 * (k : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
          congr 1
          have hsub : ((2 * k - j : ℕ) : ℂ) = 2 * (k : ℂ) - (j : ℂ) := by
            rw [Nat.cast_sub hjle]
            push_cast
            rfl
          rw [hsub]
          push_cast
          ring
        rw [hexp, mul_comm]
      simp_rw [hfun]
      rw [intervalIntegral.integral_finsetSum]
      swap
      · intro j _
        apply Continuous.intervalIntegrable
        fun_prop
      simp_rw [intervalIntegral.integral_const_mul, integral_exp_I_int_mul]
      have hite : ∀ j ∈ Finset.range (2 * k + 1),
          ((2 * k).choose j : ℂ) *
            (if 2 * (j : ℤ) - 2 * (k : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) =
          if j = k then (2 * Real.pi : ℂ) * ((2 * k).choose k : ℂ) else 0 := by
        intro j _
        by_cases hjk : j = k
        · subst hjk
          simp [mul_comm]
        · have hne : 2 * (j : ℤ) - 2 * (k : ℤ) ≠ 0 := by omega
          simp [hjk, hne]
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' _ _ _]
      have hkmem : k ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
      simp only [hkmem, ↓reduceIte]
      push_cast
      rfl
    rw [intervalIntegral.integral_ofReal] at hC
    exact Complex.ofReal_injective hC
  linarith

private lemma outer_integral_catalan (k : ℕ) :
    ∫ φ in (0 : ℝ)..Real.pi, (2 * Real.cos φ) ^ (2 * k) * Real.sin φ ^ 2 =
      (Real.pi / 2) * (catalan k : ℝ) := by
  have hfun : ∀ φ : ℝ,
      (2 * Real.cos φ) ^ (2 * k) * Real.sin φ ^ 2 =
        (2 * Real.cos φ) ^ (2 * k) - (1 / 4 : ℝ) * (2 * Real.cos φ) ^ (2 * (k + 1)) := by
    intro φ
    have hcs := Real.sin_sq_add_cos_sq φ
    have hpow : (2 * Real.cos φ) ^ (2 * (k + 1)) =
        (2 * Real.cos φ) ^ (2 * k) * (4 * Real.cos φ ^ 2) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      ring
    rw [hpow]
    linear_combination (2 * Real.cos φ) ^ (2 * k) * hcs
  simp_rw [hfun]
  rw [intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,
    outer_integral_cos_pow k, outer_integral_cos_pow (k + 1)]
  have hcat_nat : (k + 1) * catalan k = (2 * k).choose k := by
    rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
    exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom k)
  have hcb_nat : (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * (k + 1) by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * (k + 1) - (k + 1) = k + 1 by omega] at h1
    rw [show 2 * k - k = k by omega] at h2
    have hf : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hpos : 0 < (k + 1) * k.factorial * k.factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hL : (k + 1) * (2 * (k + 1)).choose (k + 1) * ((k + 1) * k.factorial * k.factorial) =
        (2 * (k + 1)).choose (k + 1) * (k + 1).factorial * (k + 1).factorial := by
      rw [Nat.factorial_succ]; ring
    have hR : 2 * (2 * k + 1) * (2 * k).choose k * ((k + 1) * k.factorial * k.factorial) =
        (2 * k + 2) * (2 * k + 1) * ((2 * k).choose k * k.factorial * k.factorial) := by ring
    rw [hL, h1, hf, ← h2, hR]
  have hcat_R : ((k : ℝ) + 1) * (catalan k : ℝ) = ((2 * k).choose k : ℝ) := by
    exact_mod_cast hcat_nat
  have hcb_R : ((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
    exact_mod_cast hcb_nat
  have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hkpos
  linear_combination -(Real.pi / 4) * hcb_R - (Real.pi / 2) * hcat_R

private lemma b_eq_exp2D (m : ℕ) : (b_seq m : ℝ) = exp2D (fun x => x ^ m) := by
  unfold exp2D b_seq OMA.S_oeis_a228456.b
  have hinner : ∀ φ : ℝ,
      ∫ θ in (-Real.pi)..Real.pi, (kern φ θ) ^ m =
        2 * Real.pi * ∑ k ∈ Finset.range (m + 1),
          ((m.choose k : ℝ) ^ 2 * (2 * Real.cos φ) ^ (2 * k)) := by
    intro φ
    have hkeq : ∀ θ : ℝ, kern φ θ =
        1 + (2 * Real.cos φ) ^ 2 + 2 * (2 * Real.cos φ) * Real.cos θ := by
      intro θ; unfold kern; ring
    simp_rw [hkeq]
    exact inner_integral_pow (2 * Real.cos φ) m
  simp_rw [hinner]
  have hmul : ∀ φ : ℝ,
      (2 * Real.pi * ∑ k ∈ Finset.range (m + 1),
          ((m.choose k : ℝ) ^ 2 * (2 * Real.cos φ) ^ (2 * k))) * Real.sin φ ^ 2 =
      ∑ k ∈ Finset.range (m + 1),
        (2 * Real.pi * (m.choose k : ℝ) ^ 2) *
          ((2 * Real.cos φ) ^ (2 * k) * Real.sin φ ^ 2) := by
    intro φ
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hmul]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro k _
    apply Continuous.intervalIntegrable
    fun_prop
  simp_rw [intervalIntegral.integral_const_mul, outer_integral_catalan]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp [hpi]

private lemma continuous_inner_kern {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    Continuous (fun φ : ℝ => ∫ θ in a..b, f (kern φ θ)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun φ θ => f (kern φ θ)) (hf.comp continuous_kern) a b

private lemma exp2D_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    exp2D (fun x => f x + g x) = exp2D f + exp2D g := by
  unfold exp2D
  have h1 : ∀ φ : ℝ,
      ∫ θ in (-Real.pi)..Real.pi, (f (kern φ θ) + g (kern φ θ)) =
      (∫ θ in (-Real.pi)..Real.pi, f (kern φ θ)) +
      (∫ θ in (-Real.pi)..Real.pi, g (kern φ θ)) := fun φ =>
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (hf.comp (continuous_kern.comp (continuous_const.prodMk continuous_id))) _ _)
      (Continuous.intervalIntegrable (hg.comp (continuous_kern.comp (continuous_const.prodMk continuous_id))) _ _)
  simp_rw [h1, add_mul]
  have hcF : Continuous (fun φ : ℝ => (∫ θ in (-Real.pi)..Real.pi, f (kern φ θ)) * Real.sin φ ^ 2) :=
    (continuous_inner_kern hf (-Real.pi) Real.pi).mul (by fun_prop)
  have hcG : Continuous (fun φ : ℝ => (∫ θ in (-Real.pi)..Real.pi, g (kern φ θ)) * Real.sin φ ^ 2) :=
    (continuous_inner_kern hg (-Real.pi) Real.pi).mul (by fun_prop)
  rw [intervalIntegral.integral_add (hcF.intervalIntegrable _ _) (hcG.intervalIntegrable _ _)]
  ring

private lemma exp2D_const_mul (c : ℝ) {f : ℝ → ℝ} :
    exp2D (fun x => c * f x) = c * exp2D f := by
  unfold exp2D
  simp_rw [intervalIntegral.integral_const_mul, mul_assoc, intervalIntegral.integral_const_mul]
  ring

private lemma exp2D_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    exp2D (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, exp2D (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [exp2D]
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Continuous (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hcsum : Continuous (fun x => ∑ i ∈ s, f i x) := continuous_finsetSum s hfs
    simp_rw [Finset.sum_insert ha]
    rw [exp2D_add hfa hcsum, ih hfs]

private lemma exp2D_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x, 0 ≤ x → x ≤ 9 → f x ≤ g x) :
    exp2D f ≤ exp2D g := by
  unfold exp2D
  have hpi2 : 0 ≤ (1 : ℝ) / Real.pi ^ 2 := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hpi2
  have hcF : Continuous (fun φ : ℝ => (∫ θ in (-Real.pi)..Real.pi, f (kern φ θ)) * Real.sin φ ^ 2) :=
    (continuous_inner_kern hf (-Real.pi) Real.pi).mul (by fun_prop)
  have hcG : Continuous (fun φ : ℝ => (∫ θ in (-Real.pi)..Real.pi, g (kern φ θ)) * Real.sin φ ^ 2) :=
    (continuous_inner_kern hg (-Real.pi) Real.pi).mul (by fun_prop)
  refine intervalIntegral.integral_mono_on Real.pi_pos.le (hcF.intervalIntegrable _ _)
    (hcG.intervalIntegrable _ _) fun φ _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    ((hf.comp (continuous_kern.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
    ((hg.comp (continuous_kern.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
    fun θ _ => hfg (kern φ θ) (kern_nonneg φ θ) (kern_le_nine φ θ)

private lemma exp2D_one : exp2D (fun _ => 1) = 1 := by
  have h := b_eq_exp2D 0
  simp only [pow_zero] at h
  have hb0 : b_seq 0 = 1 := by simp [b_seq, OMA.S_oeis_a228456.b, catalan_zero]
  rw [hb0] at h
  simpa using h.symm

/-! ### Section 2: Hankel Quadratic Forms, Hadamard Upper Bound, and Schur Lower Bound -/

private def Hmat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => (b_seq (i + j) : ℝ)

private lemma Hmat_symm (n : ℕ) : (Hmat n).IsSymm := by
  ext i j
  simp [Hmat, add_comm]

private lemma Hmat_det_eq (n : ℕ) : (Hmat n).det = (a_seq n : ℝ) := by
  unfold Hmat a_seq OMA.S_oeis_a228456.a
  have h := (RingHom.map_det (Int.castRingHom ℝ)
    (Matrix.of fun i j : Fin (n + 1) => b_seq (i + j))).symm
  have hmap : (Int.castRingHom ℝ).mapMatrix (Matrix.of fun i j : Fin (n + 1) => b_seq (i + j)) =
      Matrix.of fun i j : Fin (n + 1) => (b_seq (i + j) : ℝ) := by
    ext i j; simp
  rw [hmap] at h
  exact h

private noncomputable def polyOfVec {n : ℕ} (v : Fin (n + 1) → ℝ) : Polynomial ℝ :=
  ∑ i : Fin (n + 1), Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)

private lemma eval_polyOfVec {n : ℕ} (v : Fin (n + 1) → ℝ) (x : ℝ) :
    (polyOfVec v).eval x = ∑ i : Fin (n + 1), v i * x ^ (i : ℕ) := by
  simp [polyOfVec, Polynomial.eval_finsetSum]

private lemma quadForm_Hmat {n : ℕ} (v : Fin (n + 1) → ℝ) :
    dotProduct v ((Hmat n).mulVec v) = exp2D (fun x => ((polyOfVec v).eval x) ^ 2) := by
  have hfun : ∀ x : ℝ, ((polyOfVec v).eval x) ^ 2 =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (v i * v j) * x ^ ((i : ℕ) + (j : ℕ)) := by
    intro x
    rw [eval_polyOfVec, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  simp_rw [hfun]
  rw [exp2D_finset_sum]
  swap
  · intro i _
    exact continuous_finsetSum _ fun j _ => by fun_prop
  simp only [dotProduct, Matrix.mulVec, Hmat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [exp2D_finset_sum]
  swap
  · intro j _
    fun_prop
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [exp2D_const_mul, ← b_eq_exp2D]
  ring

private lemma quadForm_Hmat_nonneg {n : ℕ} (v : Fin (n + 1) → ℝ) :
    0 ≤ dotProduct v ((Hmat n).mulVec v) := by
  rw [quadForm_Hmat]
  have h0 : exp2D (fun _ => 0) = 0 := by
    simpa using exp2D_const_mul 0 (f := fun _ => 1)
  rw [← h0]
  exact exp2D_mono continuous_const ((continuous_poly_eval _).pow 2) fun x _ _ => sq_nonneg _

/- Elementary Hadamard inequality for symmetric PSD real matrices. -/
open InnerProductSpace WithLp
open scoped InnerProductSpace MatrixOrder

private lemma gram_det_le {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    (Matrix.gram ℝ v).det ≤ ∏ i, inner ℝ (v i) (v i) := by
  let b := gramSchmidtOrthonormalBasis (𝕜 := ℝ) (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n)) v
  have hg := Matrix.gram_eq_conjTranspose_mul b v
  change Matrix.gram ℝ v = (b.toBasis.toMatrix v)ᴴ * b.toBasis.toMatrix v at hg
  rw [hg, Matrix.det_mul, Matrix.det_conjTranspose]
  change (b.toBasis.det v) * (b.toBasis.det v) ≤ _
  rw [gramSchmidtOrthonormalBasis_det, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun i _ => mul_self_nonneg _) fun i _ => ?_
  simpa [real_inner_self_eq_norm_sq, b.orthonormal.1 i] using real_inner_mul_inner_self_le (b i) (v i)

private lemma hadamard_psd {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hsymm : M.IsSymm) (hpsd : ∀ v, 0 ≤ dotProduct v (M.mulVec v)) :
    0 ≤ M.det ∧ M.det ≤ ∏ i : Fin m, M i i := by
  have hM : M.PosSemidef := .of_dotProduct_mulVec_nonneg (by simpa [Matrix.IsHermitian] using hsymm.eq) (by simpa using hpsd)
  refine ⟨hM.det_nonneg, ?_⟩
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  let v : Fin m → EuclideanSpace ℝ (Fin m) := fun i => toLp 2 (fun j => B j i)
  have hg : Matrix.gram ℝ v = M := by
    rw [hB]
    ext i j
    simp [Matrix.gram, v, EuclideanSpace.inner_toLp_toLp, Matrix.mul_apply, dotProduct, mul_comm]
  simpa [← hg, Matrix.gram_apply] using gram_det_le v



/-- Upper bound on Hankel determinant from any family of monic polynomials `p k` of degree `k`. -/
private lemma Hmat_det_le_prod_monic (n : ℕ) (p : ℕ → Polynomial ℝ)
    (hdeg : ∀ k ≤ n, (p k).natDegree = k)
    (hmon : ∀ k ≤ n, (p k).leadingCoeff = 1) :
    (Hmat n).det ≤ ∏ k ∈ Finset.range (n + 1), exp2D (fun x => ((p k).eval x) ^ 2) := by
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j => (p i).coeff j
  have hP_tri : P.IsLowerTriangular := by
    intro i j hij
    change (p i).coeff j = 0
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [hdeg i (Nat.lt_succ_iff.mp i.isLt)]
    exact hij
  have hP_det : P.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular P hP_tri]
    refine Finset.prod_eq_one fun i _ => ?_
    change (p i).coeff i = 1
    have hd := hdeg i (Nat.lt_succ_iff.mp i.isLt)
    have hm := hmon i (Nat.lt_succ_iff.mp i.isLt)
    rw [Polynomial.leadingCoeff, hd] at hm
    exact hm
  let G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := P * Hmat n * Pᵀ
  have hG_det : G.det = (Hmat n).det := by
    simp [G, Matrix.det_mul, Matrix.det_transpose, hP_det]
  have hG_symm : G.IsSymm := by
    change Gᵀ = G
    simp only [G, Matrix.transpose_mul, Matrix.transpose_transpose, (Hmat_symm n).eq, Matrix.mul_assoc]
  have hG_psd : ∀ v, 0 ≤ dotProduct v (G.mulVec v) := by
    intro v
    have h1 : dotProduct v (G.mulVec v) = dotProduct (Pᵀ.mulVec v) ((Hmat n).mulVec (Pᵀ.mulVec v)) := by
      dsimp only [G]
      rw [Matrix.mul_assoc P (Hmat n) Pᵀ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [h1]
    exact quadForm_Hmat_nonneg _
  have hhad := (hadamard_psd G hG_symm hG_psd).2
  rw [hG_det] at hhad
  have hdiag : ∀ i : Fin (n + 1), G i i = exp2D (fun x => ((p i).eval x) ^ 2) := by
    intro i
    let v : Fin (n + 1) → ℝ := fun j => P i j
    have hv : G i i = dotProduct v ((Hmat n).mulVec v) := by
      simp only [G, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, v,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hv, quadForm_Hmat]
    have hpeq : polyOfVec v = p i := by
      ext m
      by_cases hm : m < n + 1
      · simp only [polyOfVec, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp [v, P]
        · intro b _ hb
          have hne : m ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · have h1 : (polyOfVec v).coeff m = 0 := by
          simp only [polyOfVec, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
          refine Finset.sum_eq_zero fun b _ => ?_
          have hne : m ≠ (b : ℕ) := by omega
          simp [hne]
        have h2 : (p i).coeff m = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          rw [hdeg i (Nat.lt_succ_iff.mp i.isLt)]
          omega
        rw [h1, h2]
    rw [hpeq]
  calc
    (Hmat n).det ≤ ∏ i : Fin (n + 1), G i i := hhad
    _ = ∏ i : Fin (n + 1), exp2D (fun x => ((p i).eval x) ^ 2) :=
      Finset.prod_congr rfl fun i _ => hdiag i
    _ = ∏ k ∈ Finset.range (n + 1), exp2D (fun x => ((p k).eval x) ^ 2) := by
      rw [Fin.prod_univ_eq_prod_range (fun k : ℕ => exp2D (fun x => ((p k).eval x) ^ 2))]

/-- Lower bound on Hankel determinant from a lower bound `c k` over all monic degree-`k` polynomials. -/
private lemma prod_le_Hmat_det (c : ℕ → ℝ) (hc_pos : ∀ k, 0 < c k)
    (hc : ∀ k (q : Polynomial ℝ), q.natDegree = k → q.leadingCoeff = 1 →
      c k ≤ exp2D (fun x => (q.eval x) ^ 2)) :
    ∀ n : ℕ, ∏ k ∈ Finset.range (n + 1), c k ≤ (Hmat n).det
  | 0 => by
    rw [Finset.prod_range_one]
    have hdet0 : (Hmat 0).det = exp2D (fun x => ((1 : Polynomial ℝ).eval x) ^ 2) := by
      simp [Hmat, Matrix.det_unique, b_eq_exp2D]
    rw [hdet0]
    exact hc 0 1 Polynomial.natDegree_one Polynomial.leadingCoeff_one
  | n + 1 => by
    have hIH := prod_le_Hmat_det c hc_pos hc n
    have hprod_pos : 0 < ∏ k ∈ Finset.range (n + 1), c k :=
      Finset.prod_pos fun k _ => hc_pos k
    have hAn_pos : 0 < (Hmat n).det := lt_of_lt_of_le hprod_pos hIH
    have hAn_unit : IsUnit (Hmat n).det := isUnit_iff_ne_zero.mpr hAn_pos.ne'
    haveI : Invertible (Hmat n) := Matrix.invertibleOfIsUnitDet (Hmat n) hAn_unit
    let f : Fin (n + 1) ⊕ Unit ≃ Fin (n + 2) :=
      { toFun := Sum.elim Fin.castSucc (fun _ => Fin.last (n + 1))
        invFun := fun i => Fin.lastCases (Sum.inr ()) Sum.inl i
        left_inv := fun x => by
          cases x with
          | inl i => simp [Fin.lastCases_castSucc]
          | inr u => cases u; simp [Fin.lastCases_last]
        right_inv := fun i =>
          Fin.lastCases (by simp [Fin.lastCases_last]) (fun j => by simp [Fin.lastCases_castSucc]) i }
    let u : Fin (n + 1) → ℝ := fun i => (b_seq ((i : ℕ) + (n + 1)) : ℝ)
    let d : ℝ := (b_seq (2 * (n + 1)) : ℝ)
    let M' : Matrix (Fin (n + 1) ⊕ Unit) (Fin (n + 1) ⊕ Unit) ℝ :=
      Matrix.reindex f.symm f.symm (Hmat (n + 1))
    have hM'_eq : M' = Matrix.fromBlocks
        (Hmat n)
        (Matrix.of fun i (_ : Unit) => u i)
        (Matrix.of fun (_ : Unit) j => u j)
        (Matrix.of fun (_ _ : Unit) => d) := by
      ext x y
      cases x with
      | inl i =>
        cases y with
        | inl j => simp [M', f, Hmat]
        | inr v => cases v; simp [M', f, Hmat, u]
      | inr v =>
        cases v
        cases y with
        | inl j => simp [M', f, Hmat, u, add_comm]
        | inr w =>
          cases w
          simp [M', f, Hmat, d, two_mul]
    have hschur : (Hmat (n + 1)).det =
        (Hmat n).det * (d - dotProduct u ((⅟(Hmat n)).mulVec u)) := by
      rw [← Matrix.det_reindex_self f.symm (Hmat (n + 1))]
      change M'.det = _
      rw [hM'_eq, Matrix.det_fromBlocks₁₁]
      congr 1
      rw [Matrix.det_unique]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, dotProduct, Matrix.mulVec]
      congr 1
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    let w : Fin (n + 1) → ℝ := -((⅟(Hmat n)).mulVec u)
    let v : Fin (n + 2) → ℝ := Fin.lastCases (1 : ℝ) w
    have hquad : dotProduct v ((Hmat (n + 1)).mulVec v) =
        d - dotProduct u ((⅟(Hmat n)).mulVec u) := by
      have hAw : (Hmat n).mulVec w = -u := by
        dsimp [w]
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, mul_invOf_self, Matrix.one_mulVec]
      have hmul_cast : ∀ i : Fin (n + 1),
          ((Hmat (n + 1)).mulVec v) i.castSucc = 0 := by
        intro i
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
        simp only [v, Fin.lastCases_castSucc, Fin.lastCases_last, mul_one]
        have h1 : ∑ j : Fin (n + 1), Hmat (n + 1) i.castSucc j.castSucc * w j =
            ((Hmat n).mulVec w) i := rfl
        have h2 : Hmat (n + 1) i.castSucc (Fin.last (n + 1)) = u i := by
          simp [Hmat, u]
        rw [h1, h2, hAw]
        simp
      have hmul_last : ((Hmat (n + 1)).mulVec v) (Fin.last (n + 1)) =
          d - dotProduct u ((⅟(Hmat n)).mulVec u) := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
        simp only [v, Fin.lastCases_castSucc, Fin.lastCases_last, mul_one]
        have h1 : ∀ j : Fin (n + 1),
            Hmat (n + 1) (Fin.last (n + 1)) j.castSucc = u j := fun j => by
          simp [Hmat, u, add_comm]
        have h2 : Hmat (n + 1) (Fin.last (n + 1)) (Fin.last (n + 1)) = d := by
          simp [Hmat, d, two_mul]
        simp_rw [h1, h2]
        have hdot : ∑ j : Fin (n + 1), u j * w j = -dotProduct u ((⅟(Hmat n)).mulVec u) := by
          dsimp [w, dotProduct]
          simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
        rw [hdot]
        ring
      rw [dotProduct, Fin.sum_univ_castSucc]
      simp only [hmul_cast, mul_zero, Finset.sum_const_zero, zero_add, v,
        Fin.lastCases_last, one_mul, hmul_last]
    have hpoly_deg : (polyOfVec v).natDegree = n + 1 := by
      have hcoeff_top : (polyOfVec v).coeff (n + 1) = 1 := by
        simp only [polyOfVec, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single (Fin.last (n + 1))]
        · simp [v, Fin.lastCases_last]
        · intro b _ hb
          have hne : n + 1 ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hcoeff_gt : ∀ m, n + 1 < m → (polyOfVec v).coeff m = 0 := by
        intro m hm
        simp only [polyOfVec, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne : m ≠ (b : ℕ) := by omega
        simp [hne]
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        exact hcoeff_gt
      · exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_top]; norm_num)
    have hpoly_mon : (polyOfVec v).leadingCoeff = 1 := by
      rw [Polynomial.leadingCoeff, hpoly_deg]
      simp only [polyOfVec, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (Fin.last (n + 1))]
      · simp [v, Fin.lastCases_last]
      · intro b _ hb
        have hne : n + 1 ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hstep : c (n + 1) ≤ d - dotProduct u ((⅟(Hmat n)).mulVec u) := by
      rw [← hquad, quadForm_Hmat]
      exact hc (n + 1) (polyOfVec v) hpoly_deg hpoly_mon
    rw [Finset.prod_range_succ, hschur]
    exact mul_le_mul hIH hstep (hc_pos (n + 1)).le hAn_pos.le

/-! ### Section 3: Monic Chebyshev T_k Upper Bound -/

private noncomputable abbrev chebT (k : ℕ) : Polynomial ℝ := Polynomial.Chebyshev.T ℝ k
private lemma chebT_eval_cos (k : ℕ) (t : ℝ) :
    (chebT k).eval (Real.cos t) = Real.cos ((k : ℝ) * t) := by
  simpa [chebT] using Polynomial.Chebyshev.T_real_cos t (k : ℤ)


private lemma abs_chebT_le_one (k : ℕ) {y : ℝ} (hy1 : -1 ≤ y) (hy2 : y ≤ 1) :
    |(chebT k).eval y| ≤ 1 := by
  have hcos : Real.cos (Real.arccos y) = y := Real.cos_arccos hy1 hy2
  rw [← hcos, chebT_eval_cos]
  exact Real.abs_cos_le_one _

private lemma chebT_deg_lc (k : ℕ) :
    (chebT k).natDegree = k ∧
      (chebT k).leadingCoeff = if k = 0 then 1 else (2 : ℝ) ^ (k - 1) := by
  simp only [chebT, Polynomial.Chebyshev.natDegree_T, Polynomial.Chebyshev.leadingCoeff_T, Int.natAbs_natCast]
  split_ifs with h <;> simp_all


private noncomputable def monicCheb (k : ℕ) : Polynomial ℝ :=
  if k = 0 then 1
  else Polynomial.C (2 * ((9 : ℝ) / 4) ^ k) *
    (chebT k).comp (Polynomial.C (2 / 9) * Polynomial.X - Polynomial.C 1)

private lemma monicCheb_deg_lc (k : ℕ) :
    (monicCheb k).natDegree = k ∧ (monicCheb k).leadingCoeff = 1 := by
  by_cases hk : k = 0
  · subst hk; simp [monicCheb]
  · simp only [monicCheb, hk, ↓reduceIte]
    set L : Polynomial ℝ := Polynomial.C (2 / 9) * Polynomial.X - Polynomial.C 1
    have hL_deg : L.natDegree = 1 := by
      dsimp [L]
      rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X]
      · rw [Polynomial.natDegree_neg, Polynomial.natDegree_C,
          Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X]
        norm_num
    have hL_lc : L.leadingCoeff = 2 / 9 := by
      dsimp [L]
      rw [sub_eq_add_neg, add_comm, Polynomial.leadingCoeff_add_of_degree_lt]
      · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, mul_one]
      · rw [Polynomial.degree_neg]
        apply Polynomial.degree_lt_degree
        rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X]
        norm_num
    have hT := chebT_deg_lc k
    have hT_lc : (chebT k).leadingCoeff = (2 : ℝ) ^ (k - 1) := by
      simpa [hk] using hT.2
    have hc_ne : (2 * ((9 : ℝ) / 4) ^ k) ≠ 0 := by positivity
    have hcomp_deg : ((chebT k).comp L).natDegree = k := by
      rw [Polynomial.natDegree_comp, hT.1, hL_deg, mul_one]
    have hcomp_lc : ((chebT k).comp L).leadingCoeff = (2 : ℝ) ^ (k - 1) * (2 / 9) ^ k := by
      rw [Polynomial.leadingCoeff_comp (by rw [hL_deg]; norm_num), hT_lc, hL_lc, hT.1]
    refine ⟨?_, ?_⟩
    · rw [Polynomial.natDegree_C_mul hc_ne, hcomp_deg]
    · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hcomp_lc]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [Nat.succ_sub_one, pow_succ, pow_succ]
      have hprod : (2 : ℝ) ^ m * (2 / 9) ^ m * (9 / 4) ^ m = 1 := by
        rw [← mul_pow, ← mul_pow]; norm_num
      calc 2 * (((9 : ℝ) / 4) ^ m * (9 / 4)) * ((2 : ℝ) ^ m * ((2 / 9) ^ m * (2 / 9)))
          = ((2 : ℝ) ^ m * (2 / 9) ^ m * (9 / 4) ^ m) * (2 * (9 / 4) * (2 / 9)) := by ring
        _ = 1 := by rw [hprod]; norm_num

private lemma monicCheb_sq_le (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx9 : x ≤ 9) :
    ((monicCheb k).eval x) ^ 2 ≤ 4 * ((9 : ℝ) / 4) ^ (2 * k) := by
  by_cases hk : k = 0
  · subst hk; simp only [monicCheb, ↓reduceIte, Polynomial.eval_one]; norm_num
  · simp only [monicCheb, hk, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X]
    have hy1 : -1 ≤ (2 / 9 : ℝ) * x - 1 := by linarith
    have hy2 : (2 / 9 : ℝ) * x - 1 ≤ 1 := by linarith
    have habs := abs_chebT_le_one k hy1 hy2
    have hsq : ((chebT k).eval ((2 / 9 : ℝ) * x - 1)) ^ 2 ≤ 1 := by
      nlinarith [sq_abs ((chebT k).eval ((2 / 9 : ℝ) * x - 1)),
        abs_nonneg ((chebT k).eval ((2 / 9 : ℝ) * x - 1))]
    have hpow : (2 * ((9 : ℝ) / 4) ^ k) ^ 2 = 4 * ((9 : ℝ) / 4) ^ (2 * k) := by
      rw [mul_pow, ← pow_mul, mul_comm k 2]
      norm_num
    rw [mul_pow, hpow]
    nlinarith [show (0 : ℝ) ≤ 4 * ((9 : ℝ) / 4) ^ (2 * k) by positivity]

/-! ### Section 4: Monic Chebyshev U_k Lower Bound on [-1, 1] and [a, b] -/

private noncomputable abbrev chebU (k : ℕ) : Polynomial ℝ := Polynomial.Chebyshev.U ℝ k
private lemma chebU_eval_cos_mul_sin (k : ℕ) (t : ℝ) :
    (chebU k).eval (Real.cos t) * Real.sin t = Real.sin (((k + 1 : ℕ) : ℝ) * t) := by
  simpa [chebU] using Polynomial.Chebyshev.U_real_cos t (k : ℤ)
private lemma chebU_deg_lc (k : ℕ) :
    (chebU k).natDegree = k ∧ (chebU k).leadingCoeff = (2 : ℝ) ^ k := by
  simp [chebU]



private lemma integral_cos_int_mul_zero_pi (d : ℤ) :
    ∫ t in (0 : ℝ)..Real.pi, Real.cos ((d : ℝ) * t) = if d = 0 then Real.pi else 0 := by
  by_cases hd : d = 0
  · subst hd; simp
  · simp only [hd, ↓reduceIte]
    have hne : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x : ℝ => Real.sin ((d : ℝ) * x) / (d : ℝ)) (Real.cos ((d : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => (d : ℝ) * x) (d : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (d : ℝ)
      have h2 := h1.sin.div_const (d : ℝ)
      simpa [mul_div_cancel_right₀ _ hne] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hsinpi : Real.sin ((d : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi d
    simp [hsinpi]

private lemma integral_sin_mul_sin (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∫ t in (0 : ℝ)..Real.pi, Real.sin ((m : ℝ) * t) * Real.sin ((n : ℝ) * t) =
      if m = n then Real.pi / 2 else 0 := by
  have hfun : ∀ t : ℝ,
      Real.sin ((m : ℝ) * t) * Real.sin ((n : ℝ) * t) =
        (1 / 2 : ℝ) * (Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) -
          Real.cos ((((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t)) := by
    intro t
    have h1 := Real.cos_sub ((m : ℝ) * t) ((n : ℝ) * t)
    have h2 := Real.cos_add ((m : ℝ) * t) ((n : ℝ) * t)
    have hs1 : (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t = (m : ℝ) * t - (n : ℝ) * t := by push_cast; ring
    have hs2 : (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t = (m : ℝ) * t + (n : ℝ) * t := by push_cast; ring
    rw [hs1, hs2]
    linarith
  simp_rw [hfun]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_int_mul_zero_pi, integral_cos_int_mul_zero_pi]
  have hplus : (m : ℤ) + (n : ℤ) ≠ 0 := by omega
  simp only [hplus, ↓reduceIte, sub_zero]
  by_cases hmn : m = n
  · subst hmn; simp [div_eq_mul_inv, mul_comm]
  · have hsub : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
    simp [hmn, hsub]

private lemma integral_poly_lt_deg_orthog (k : ℕ) :
    ∀ d : ℕ, d < k → ∀ r : Polynomial ℝ, r.natDegree ≤ d →
      ∫ t in (0 : ℝ)..Real.pi,
        r.eval (Real.cos t) * Real.sin t * Real.sin (((k + 1 : ℕ) : ℝ) * t) = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hdk r hr
    by_cases hr0 : r = 0
    · simp [hr0]
    · set m : ℕ := r.natDegree
      have hmk : m < k := lt_of_le_of_lt hr hdk
      set c : ℝ := r.leadingCoeff / (2 : ℝ) ^ m
      set r' : Polynomial ℝ := r - Polynomial.C c * chebU m
      have hr_eq : r = Polynomial.C c * chebU m + r' := by dsimp [r']; ring
      have hr'_int : ∫ t in (0 : ℝ)..Real.pi,
          r'.eval (Real.cos t) * Real.sin t * Real.sin (((k + 1 : ℕ) : ℝ) * t) = 0 := by
        by_cases hr'0 : r' = 0
        · simp [hr'0]
        · have hr'_lt : r'.natDegree < m := by
            have hU := chebU_deg_lc m
            have hdeg_term : (Polynomial.C c * chebU m).natDegree = m := by
              have hcne : c ≠ 0 := by
                dsimp [c]
                exact div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hr0) (by positivity)
              rw [Polynomial.natDegree_C_mul hcne, hU.1]
            have hcoeff_m : r'.coeff m = 0 := by
              dsimp [r', c]
              rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
              have hUm : (chebU m).coeff m = (2 : ℝ) ^ m := by
                have := hU.2; rw [Polynomial.leadingCoeff, hU.1] at this; exact this
              have hrm : r.coeff m = r.leadingCoeff := rfl
              rw [hUm, hrm, div_mul_cancel₀ _ (by positivity), sub_self]
            have hle : r'.natDegree ≤ m := by
              refine le_trans (Polynomial.natDegree_sub_le r _) ?_
              simp [m, hdeg_term]
            exact lt_of_le_of_ne hle fun heq => by
              have hne : r'.coeff r'.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr'0
              rw [heq] at hne
              exact hne hcoeff_m
          exact ih r'.natDegree (lt_of_lt_of_le hr'_lt hr) (lt_trans hr'_lt hmk) r' le_rfl
      have hU_int : ∫ t in (0 : ℝ)..Real.pi,
          (Polynomial.C c * chebU m).eval (Real.cos t) * Real.sin t *
            Real.sin (((k + 1 : ℕ) : ℝ) * t) = 0 := by
        have hfun : ∀ t : ℝ,
            (Polynomial.C c * chebU m).eval (Real.cos t) * Real.sin t *
              Real.sin (((k + 1 : ℕ) : ℝ) * t) =
            c * (Real.sin (((m + 1 : ℕ) : ℝ) * t) * Real.sin (((k + 1 : ℕ) : ℝ) * t)) := by
          intro t
          simp only [Polynomial.eval_mul, Polynomial.eval_C]
          calc c * (chebU m).eval (Real.cos t) * Real.sin t * Real.sin (((k + 1 : ℕ) : ℝ) * t)
              = c * (((chebU m).eval (Real.cos t) * Real.sin t) * Real.sin (((k + 1 : ℕ) : ℝ) * t)) := by ring
            _ = c * (Real.sin (((m + 1 : ℕ) : ℝ) * t) * Real.sin (((k + 1 : ℕ) : ℝ) * t)) := by
              rw [chebU_eval_cos_mul_sin m t]
        simp_rw [hfun]
        rw [intervalIntegral.integral_const_mul,
          integral_sin_mul_sin (m + 1) (k + 1) (Nat.succ_pos m) (Nat.succ_pos k)]
        have hne : m + 1 ≠ k + 1 := by omega
        simp only [hne, ↓reduceIte, mul_zero]
      have hsplit : ∀ t : ℝ,
          r.eval (Real.cos t) * Real.sin t * Real.sin (((k + 1 : ℕ) : ℝ) * t) =
          (Polynomial.C c * chebU m).eval (Real.cos t) * Real.sin t *
            Real.sin (((k + 1 : ℕ) : ℝ) * t) +
          r'.eval (Real.cos t) * Real.sin t * Real.sin (((k + 1 : ℕ) : ℝ) * t) := by
        intro t
        rw [hr_eq, Polynomial.eval_add]
        ring
      simp_rw [hsplit]
      have hc1 : Continuous (fun t : ℝ => (Polynomial.C c * chebU m).eval (Real.cos t) *
          Real.sin t * Real.sin (((k + 1 : ℕ) : ℝ) * t)) :=
        (((continuous_poly_eval _).comp Real.continuous_cos).mul Real.continuous_sin).mul (by fun_prop)
      have hc2 : Continuous (fun t : ℝ => r'.eval (Real.cos t) *
          Real.sin t * Real.sin (((k + 1 : ℕ) : ℝ) * t)) :=
        (((continuous_poly_eval _).comp Real.continuous_cos).mul Real.continuous_sin).mul (by fun_prop)
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        hU_int, hr'_int, add_zero]

private lemma integral_monic_chebU_inner (k : ℕ) (q : Polynomial ℝ)
    (hdeg : q.natDegree = k) (hmon : q.leadingCoeff = 1) :
    ∫ t in (0 : ℝ)..Real.pi,
      q.eval (Real.cos t) * Real.sin t * Real.sin (((k + 1 : ℕ) : ℝ) * t) =
      Real.pi / (2 * (2 : ℝ) ^ k) := by
  set c : ℝ := 1 / (2 : ℝ) ^ k
  set r : Polynomial ℝ := q - Polynomial.C c * chebU k
  have hq_eq : q = Polynomial.C c * chebU k + r := by dsimp [r]; ring
  have hr_int : ∫ t in (0 : ℝ)..Real.pi,
      r.eval (Real.cos t) * Real.sin t * Real.sin (((k + 1 : ℕ) : ℝ) * t) = 0 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hr_lt : r.natDegree < k := by
        have hU := chebU_deg_lc k
        have hdeg_term : (Polynomial.C c * chebU k).natDegree = k := by
          rw [Polynomial.natDegree_C_mul (by dsimp [c]; positivity), hU.1]
        have hcoeff_k : r.coeff k = 0 := by
          dsimp [r, c]
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          have hUk : (chebU k).coeff k = (2 : ℝ) ^ k := by
            have := hU.2; rw [Polynomial.leadingCoeff, hU.1] at this; exact this
          have hqk : q.coeff k = 1 := by rw [← hdeg]; exact hmon
          rw [hUk, hqk, one_div_mul_cancel (by positivity), sub_self]
        have hle : r.natDegree ≤ k := by
          refine le_trans (Polynomial.natDegree_sub_le q _) ?_
          simp [hdeg, hdeg_term]
        exact lt_of_le_of_ne hle fun heq => by
          have hne : r.coeff r.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr0
          rw [heq] at hne
          exact hne hcoeff_k
      exact integral_poly_lt_deg_orthog k r.natDegree hr_lt r le_rfl
  have hU_int : ∫ t in (0 : ℝ)..Real.pi,
      (Polynomial.C c * chebU k).eval (Real.cos t) * Real.sin t *
        Real.sin (((k + 1 : ℕ) : ℝ) * t) = Real.pi / (2 * (2 : ℝ) ^ k) := by
    have hfun : ∀ t : ℝ,
        (Polynomial.C c * chebU k).eval (Real.cos t) * Real.sin t *
          Real.sin (((k + 1 : ℕ) : ℝ) * t) =
        c * (Real.sin (((k + 1 : ℕ) : ℝ) * t) * Real.sin (((k + 1 : ℕ) : ℝ) * t)) := by
      intro t
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      calc c * (chebU k).eval (Real.cos t) * Real.sin t * Real.sin (((k + 1 : ℕ) : ℝ) * t)
          = c * (((chebU k).eval (Real.cos t) * Real.sin t) * Real.sin (((k + 1 : ℕ) : ℝ) * t)) := by ring
        _ = c * (Real.sin (((k + 1 : ℕ) : ℝ) * t) * Real.sin (((k + 1 : ℕ) : ℝ) * t)) := by
          rw [chebU_eval_cos_mul_sin k t]
    simp_rw [hfun]
    rw [intervalIntegral.integral_const_mul,
      integral_sin_mul_sin (k + 1) (k + 1) (Nat.succ_pos k) (Nat.succ_pos k)]
    simp only [↓reduceIte, c]
    ring
  have hsplit : ∀ t : ℝ,
      q.eval (Real.cos t) * Real.sin t * Real.sin (((k + 1 : ℕ) : ℝ) * t) =
      (Polynomial.C c * chebU k).eval (Real.cos t) * Real.sin t *
        Real.sin (((k + 1 : ℕ) : ℝ) * t) +
      r.eval (Real.cos t) * Real.sin t * Real.sin (((k + 1 : ℕ) : ℝ) * t) := by
    intro t
    rw [hq_eq, Polynomial.eval_add]
    ring
  simp_rw [hsplit]
  have hc1 : Continuous (fun t : ℝ => (Polynomial.C c * chebU k).eval (Real.cos t) *
      Real.sin t * Real.sin (((k + 1 : ℕ) : ℝ) * t)) :=
    (((continuous_poly_eval _).comp Real.continuous_cos).mul Real.continuous_sin).mul (by fun_prop)
  have hc2 : Continuous (fun t : ℝ => r.eval (Real.cos t) *
      Real.sin t * Real.sin (((k + 1 : ℕ) : ℝ) * t)) :=
    (((continuous_poly_eval _).comp Real.continuous_cos).mul Real.continuous_sin).mul (by fun_prop)
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    hU_int, hr_int, add_zero]

private lemma intervalIntegral_cauchy_schwarz {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ t in a..b, f t * g t) ^ 2 ≤ (∫ t in a..b, f t ^ 2) * (∫ t in a..b, g t ^ 2) := by
  set A := ∫ t in a..b, f t ^ 2
  set B := ∫ t in a..b, f t * g t
  set C := ∫ t in a..b, g t ^ 2
  have hquad : ∀ lam : ℝ, 0 ≤ A + 2 * lam * B + lam ^ 2 * C := by
    intro lam
    have hnn : 0 ≤ ∫ t in a..b, (f t + lam * g t) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
    have hexp : ∀ t : ℝ, (f t + lam * g t) ^ 2 =
        f t ^ 2 + 2 * lam * (f t * g t) + lam ^ 2 * g t ^ 2 := fun t => by ring
    simp_rw [hexp] at hnn
    rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  have hd := discrim_le_zero (a := C) (b := 2 * B) (c := A)
    (fun x => by nlinarith [hquad x])
  dsimp only [discrim] at hd
  nlinarith

private lemma intervalIntegral_mono_subinterval {f : ℝ → ℝ} (hf : Continuous f)
    (hnn : ∀ x, 0 ≤ f x) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ x in b..c, f x ≤ ∫ x in a..d, f x := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume) (a := a) (b := b) (c := c)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume) (a := a) (b := c) (c := d)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have hn1 : 0 ≤ ∫ x in a..b, f x := intervalIntegral.integral_nonneg hab fun x _ => hnn x
  have hn2 : 0 ≤ ∫ x in c..d, f x := intervalIntegral.integral_nonneg hcd fun x _ => hnn x
  linarith

private noncomputable def shiftedRadial (r θ : ℝ) : ℝ :=
  Real.sqrt (3 - r^2 + 2*r*Real.cos θ)

private lemma rect_bound {r h b : ℝ} (ht : 0 ≤ h) (hb : h ≤ Real.pi)
    (hl : ∀ θ ∈ Set.Icc (-h) h, b ≤ shiftedRadial r θ) :
    2*h*b ≤ ∫ θ in (-Real.pi)..Real.pi, shiftedRadial r θ := by
  have hc : Continuous (shiftedRadial r) := by unfold shiftedRadial; fun_prop
  have hf := intervalIntegral_mono_subinterval hc (fun _ => Real.sqrt_nonneg _)
    (neg_le_neg hb) hb
  have hm := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) (show -h ≤ h by linarith)
    (continuous_const.intervalIntegrable (-h) h) (hc.intervalIntegrable _ _) hl
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  linarith

private lemma angular_bound {r : ℝ} (hr : 0 ≤ r) (hh : r ≤ 3) :
    3/8*(9-r^2) ≤ ∫ θ in (-Real.pi)..Real.pi, shiftedRadial r θ := by
  by_cases hs : r ≤ 1
  · have hm := rect_bound (r:=r) (h:=1) (b:=Real.sqrt 3) (by norm_num) (by linarith [Real.pi_gt_three])
      (fun θ he => by
        unfold shiftedRadial
        apply Real.sqrt_le_sqrt
        have hc := Real.one_sub_sq_div_two_le_cos (x:=θ)
        have hsq : θ^2 ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ 1+θ by linarith [he.1]) (show 0 ≤ 1-θ by linarith [he.2])]
        nlinarith [mul_nonneg hr (show 0 ≤ 2*Real.cos θ-r by linarith)])
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg (3:ℝ),sq_nonneg r]
  · have hpos : 0 < r := by linarith
    let A := (3-r)*(1+r)
    have ha : 0 ≤ A := mul_nonneg (by linarith) (by linarith)
    let h := Real.sqrt (A/(2*r))
    let b := Real.sqrt (A/2)
    have hnon : 0 ≤ h := Real.sqrt_nonneg _
    have bnon : 0 ≤ b := Real.sqrt_nonneg _
    have hsq : h^2 = A/(2*r) := Real.sq_sqrt (by positivity)
    have bsq : b^2 = A/2 := Real.sq_sqrt (by positivity)
    have hrsq : 2*r*h^2 = A := by rw [hsq]; field_simp
    have hle : h ≤ Real.pi := by
      have ha4 : A ≤ 4 := by dsimp [A]; nlinarith [sq_nonneg (r-1)]
      have h2 : h^2 ≤ 2 := by rw [hsq,div_le_iff₀ (by positivity)]; linarith
      nlinarith [Real.pi_gt_three]
    have hm := rect_bound (r:=r) (h:=h) (b:=b) hnon hle (fun θ he => by
      unfold shiftedRadial
      apply Real.sqrt_le_sqrt
      have hc := Real.one_sub_sq_div_two_le_cos (x:=θ)
      have ht : θ^2 ≤ h^2 := by nlinarith [mul_nonneg (show 0 ≤ h+θ by linarith [he.1]) (show 0 ≤ h-θ by linarith [he.2])]
      dsimp only [A] at hrsq ⊢
      nlinarith [mul_nonneg hr (show 0 ≤ Real.cos θ - 1 + h^2/2 by linarith)])
    have he2 : (2*h*b)^2*r = A^2 := by
      calc
        _ = (2*r*h^2)*(2*b^2) := by ring
        _ = _ := by rw [hrsq,bsq]; ring
    have hcomp : (3/8*(9-r^2))^2*r ≤ A^2 := by
      have haux := mul_nonneg (sub_nonneg.mpr hh)
        (show 0 ≤ 9*r^2+17*r+4 by positivity)
      have hpoly : 9*r*(3+r)^2 ≤ 64*(1+r)^2 := by nlinarith
      have hp := mul_le_mul_of_nonneg_left hpoly (sq_nonneg (3-r))
      dsimp [A]
      nlinarith only [hp]
    have hsqle : (3/8*(9-r^2))^2 ≤ (2*h*b)^2 :=
      (le_of_mul_le_mul_right (he2.symm ▸ hcomp) hpos)
    have hprod : 0 ≤ 2*h*b := by positivity
    exact le_trans (by nlinarith) hm

open MeasureTheory Set

private noncomputable def polarZ (r θ : ℝ) : ℂ := Complex.polarCoord.symm (r,θ)

private lemma polarZ_norm (r θ : ℝ) : ‖polarZ r θ‖ = |r| :=
  Complex.norm_polarCoord_symm _

private lemma polarZ_cont : Continuous (fun p : ℝ × ℝ => polarZ p.1 p.2) := by
  simp only [polarZ, Complex.polarCoord_symm_apply]
  fun_prop

private lemma polarZ_shift (r θ : ℝ) (c : ℝ) :
    ‖polarZ r θ + c‖^2 = r^2 + 2*c*r*Real.cos θ + c^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [polarZ,Complex.polarCoord_symm_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re,Complex.mul_im]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re]
  nlinarith only [congrArg (fun z : ℝ => r^2*z) (Real.sin_sq_add_cos_sq θ)]

private lemma plane_integral (f : ℂ → ℝ) (hf : Continuous f) {R : ℝ}
    (hR : 0 ≤ R) (hend : ∀ z, R < ‖z‖ → f z=0) :
    (∫ z : ℂ, f z) = ∫ r in (0:ℝ)..R, ∫ θ in (-Real.pi)..Real.pi, r*f (polarZ r θ) := by
  let F := fun p : ℝ × ℝ => p.1*f (polarZ p.1 p.2)
  have hc : Continuous F := continuous_fst.mul (hf.comp polarZ_cont)
  have hr := Complex.integral_comp_polarCoord_symm f
  change (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, F p) = _ at hr
  rw [← hr]
  have hs : Ioc (0:ℝ) R ×ˢ Ioo (-Real.pi) Real.pi ⊆ Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi :=
    Set.prod_mono (fun _ h => h.1) (by rfl)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) hs
    (fun p hp => by
      have hx : R < p.1 := by
        by_contra! hn
        exact hp.2 ⟨⟨hp.1.1,hn⟩,hp.1.2⟩
      dsimp [F]
      rw [hend _ (by rw [polarZ_norm,abs_of_pos hp.1.1]; exact hx),mul_zero])]
  have I : IntegrableOn F (Ioc (0:ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod,setIntegral_prod F I,intervalIntegral.integral_of_le hR]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r _
  dsimp only
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),← integral_Ioc_eq_integral_Ioo]

private noncomputable def diskF (g : ℝ → ℝ) (z : ℂ) : ℝ :=
  Real.sqrt (4 - ‖z-1‖^2)*g (‖z‖^2)

private lemma disk_out (g : ℝ → ℝ) (z : ℂ) (hz : 3 < ‖z‖) : diskF g z=0 := by
  have ht : ‖z‖ ≤ ‖z-1‖+1 := by
    simpa using norm_add_le (z-1) (1:ℂ)
  simp [diskF, Real.sqrt_eq_zero_of_nonpos (show 4-‖z-1‖^2 ≤ 0 by nlinarith)]

private lemma disk_shift_out (g : ℝ → ℝ) (z : ℂ) (hz : 2 < ‖z‖) : diskF g (z+1)=0 := by
  simp [diskF, Real.sqrt_eq_zero_of_nonpos (show 4-‖z‖^2 ≤ 0 by nlinarith)]

private lemma disk_shift (g : ℝ → ℝ) (r θ : ℝ) :
    diskF g (polarZ r θ + 1) =
      Real.sqrt (4-r^2) * g (1+r^2+2*r*Real.cos θ) := by
  unfold diskF
  rw [add_sub_cancel_right,polarZ_norm,sq_abs]
  have h := polarZ_shift r θ 1
  push_cast at h
  rw [h]
  ring_nf

private lemma disk_center (g : ℝ → ℝ) (r θ : ℝ) :
    diskF g (polarZ r θ) = shiftedRadial r θ * g (r^2) := by
  unfold diskF shiftedRadial
  rw [polarZ_norm,sq_abs]
  have h := polarZ_shift r θ (-1)
  push_cast at h
  rw [show polarZ r θ-1=polarZ r θ+(-1) by ring,h]
  congr 2
  ring

private noncomputable def circG (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in (-Real.pi)..Real.pi, g (1+r^2+2*r*Real.cos θ)

private lemma circ_cont {g : ℝ → ℝ} (hg : Continuous g) : Continuous (circG g) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by
    apply hg.comp
    fun_prop) _ _

private lemma circ_even (g : ℝ → ℝ) (r : ℝ) : circG g (-r) = circG g r := by
  let f := fun θ : ℝ => g (1+r^2+2*r*Real.cos θ)
  have hper : Function.Periodic f (2*Real.pi) := by
    intro θ
    simp [f,Real.cos_add_two_pi]
  have he : (fun θ => g (1+(-r)^2+2*(-r)*Real.cos θ)) = fun θ => f (θ+Real.pi) := by
    funext θ; dsimp [f]; rw [Real.cos_add_pi]; congr 1; ring
  unfold circG
  rw [he,intervalIntegral.integral_comp_add_right]
  have H := hper.intervalIntegral_add_eq (0:ℝ) (-Real.pi)
  change (∫ x in -Real.pi+Real.pi..Real.pi+Real.pi, f x) = ∫ x in -Real.pi..Real.pi, f x
  convert H using 1 <;> ring_nf

private lemma rectangular_disk (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ z : ℂ, diskF g z) =
      ∫ r in (0:ℝ)..2, r*Real.sqrt (4-r^2)*circG g r := by
  have hc : Continuous (diskF g) := by unfold diskF; fun_prop
  rw [← integral_add_right_eq_self (diskF g) (1:ℂ)]
  rw [plane_integral (fun z : ℂ => diskF g (z+1)) (hc.comp (by fun_prop)) (by norm_num : (0:ℝ)≤2) (disk_shift_out g)]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  simp_rw [disk_shift,← mul_assoc]
  exact intervalIntegral.integral_const_mul _ _

private lemma disk_upper {g : ℝ → ℝ} (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) :
    (∫ z : ℂ, diskF g z) ≤ 4*Real.pi^2*exp2D g := by
  let G := fun r : ℝ => |r| *Real.sqrt (4-r^2)*circG g r
  have hG : Continuous G := (continuous_abs.mul (by fun_prop)).mul (circ_cont hg)
  have hnG (r : ℝ) : 0 ≤ circG g r :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun _ _ => hn _)
  have he (r : ℝ) : G (-r) = G r := by simp [G,circ_even]
  have hpos : (∫ r in (0:ℝ)..2, G r) = ∫ z : ℂ, diskF g z := by
    rw [rectangular_disk g hg]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le (by norm_num)] at hr
    simp [G,abs_of_nonneg hr.1]
  have hneg : (∫ r in (-2:ℝ)..0, G r) = ∫ r in (0:ℝ)..2, G r := by
    have H := intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=2) G
    simpa [he] using H.symm
  have htotal := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (a:=(-2:ℝ)) (b:=0) (c:=2) (hG.intervalIntegrable _ _) (hG.intervalIntegrable _ _)
  rw [hneg,hpos] at htotal
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a:=(0:ℝ)) (b:=Real.pi) (f:=fun φ => 2*Real.cos φ) (f':=fun φ => -2*Real.sin φ)
    (g:=G) (fun φ _ => by simpa only [mul_neg,neg_mul] using (Real.hasDerivAt_cos φ).const_mul 2)
    (by fun_prop) hG
  simp only [Real.cos_zero,Real.cos_pi,mul_one,mul_neg_one] at hsub
  rw [intervalIntegral.integral_symm (-2:ℝ) 2,← htotal] at hsub
  have hmain : (∫ φ in (0:ℝ)..Real.pi, 4*|2*Real.cos φ| *Real.sin φ^2*circG g (2*Real.cos φ)) =
      2*(∫ z : ℂ, diskF g z) := by
    have hid : (∫ φ in (0:ℝ)..Real.pi, (G ∘ (fun φ => 2*Real.cos φ)) φ * (-2*Real.sin φ)) =
        -(∫ φ in (0:ℝ)..Real.pi, 4*|2*Real.cos φ| *Real.sin φ^2*circG g (2*Real.cos φ)) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro φ hφ
      rw [Set.uIcc_of_le Real.pi_pos.le] at hφ
      have hs : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2
      have heq : 4 - (2*Real.cos φ)^2 = (2*Real.sin φ)^2 := by nlinarith [Real.sin_sq_add_cos_sq φ]
      simp only [Function.comp_apply,G,heq,Real.sqrt_sq (by linarith : 0≤2*Real.sin φ)]
      ring
    linarith
  have right : (∫ φ in (0:ℝ)..Real.pi, 8*(Real.sin φ^2*circG g (2*Real.cos φ))) =
      8*Real.pi^2*exp2D g := by
    rw [intervalIntegral.integral_const_mul]
    unfold exp2D
    have eq : ∀ φ, Real.sin φ^2*circG g (2*Real.cos φ) =
        (∫ θ in (-Real.pi)..Real.pi, g (kern φ θ))*Real.sin φ^2 := by
      intro φ
      rw [mul_comm]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      unfold kern
      congr 1; ring
    simp_rw [eq]
    field_simp [Real.pi_ne_zero]
  have hle : (∫ φ in (0:ℝ)..Real.pi, 4*|2*Real.cos φ| *Real.sin φ^2*circG g (2*Real.cos φ)) ≤
      ∫ φ in (0:ℝ)..Real.pi, 8*(Real.sin φ^2*circG g (2*Real.cos φ)) := by
    have hc := circ_cont hg
    apply intervalIntegral.integral_mono_on Real.pi_pos.le (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro φ _
    have hle : |2*Real.cos φ| ≤ 2 := by rw [abs_mul]; simpa using
      (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one φ) (by norm_num : (0:ℝ) ≤ 2))
    nlinarith only [mul_nonneg (sub_nonneg.mpr hle) (mul_nonneg (sq_nonneg (Real.sin φ)) (hnG (2*Real.cos φ)))]
  linarith

private lemma weighted_disk {g : ℝ → ℝ} (hg : Continuous g) (hn : ∀ x, 0≤g x) :
    3*(∫ x in (0:ℝ)..9, (9-x)*g x) ≤ 64*Real.pi^2*exp2D g := by
  have hc : Continuous (diskF g) := by unfold diskF; fun_prop
  have hu := disk_upper hg hn
  rw [plane_integral _ hc (by norm_num : (0:ℝ) ≤ 3) (disk_out g)] at hu
  have D (r:ℝ) :
      (∫ θ in (-Real.pi)..Real.pi, r * diskF g (polarZ r θ)) =
      r*g (r^2)*(∫ θ in (-Real.pi)..Real.pi, shiftedRadial r θ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [disk_center]; ring
  simp_rw [D] at hu
  have hparam : Continuous (fun r : ℝ => ∫ θ in (-Real.pi)..Real.pi, shiftedRadial r θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by unfold shiftedRadial; fun_prop) _ _
  have hle : (∫ r in (0:ℝ)..3, (3/16)*(9-r^2)*g (r^2)*(2*r)) ≤
      ∫ r in (0:ℝ)..3, r*g (r^2)*(∫ θ in (-Real.pi)..Real.pi, shiftedRadial r θ) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro r hr
    have h := mul_le_mul_of_nonneg_left (angular_bound hr.1 hr.2) (mul_nonneg hr.1 (hn (r^2)))
    linarith only [h]
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a:=(0:ℝ)) (b:=(3:ℝ)) (f:=fun r => r^2) (f':=fun r => 2*r)
    (g:=fun x => (3/16)*(9-x)*g x)
    (fun r _ => by simpa using (hasDerivAt_pow 2 r)) (by fun_prop) (by fun_prop)
  dsimp only [Function.comp_apply] at hsub
  norm_num1 at hsub
  have scale : (∫ x in (0:ℝ)..9, (3/16)*(9-x)*g x) = (3/16)*(∫ x in (0:ℝ)..9, (9-x)*g x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _; ring
  linarith

private lemma odd_cos_int (k : ℕ) :
    (∫ t in (0:ℝ)..Real.pi, Real.sin t*Real.cos ((2*(k:ℝ)+3)*t)) = 0 := by
  let f := fun t : ℝ => Real.sin t*Real.cos ((2*(k:ℝ)+3)*t)
  have h1 : Real.cos ((2*(k:ℝ)+3)*Real.pi) = -1 := by
    rw [show (2*(k:ℝ)+3)*Real.pi = ((2*k+3:ℕ):ℝ)*Real.pi by push_cast;ring,
      Real.cos_nat_mul_pi,pow_add,pow_mul]
    norm_num
  have h2 : Real.sin ((2*(k:ℝ)+3)*Real.pi) = 0 := by
    rw [show (2*(k:ℝ)+3)*Real.pi = ((2*k+3:ℕ):ℝ)*Real.pi by push_cast;ring]
    exact Real.sin_nat_mul_pi _
  have hneg (t : ℝ) : f (Real.pi-t) = - f t := by
    unfold f
    rw [Real.sin_pi_sub,mul_sub,Real.cos_sub,h1,h2]
    ring
  have H := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=Real.pi) f Real.pi
  simp only [sub_self,sub_zero,hneg,intervalIntegral.integral_neg] at H
  change (∫ t in (0:ℝ)..Real.pi, f t)=0
  linarith

private lemma test_norm (k : ℕ) :
    (∫ t in (0:ℝ)..Real.pi, (Real.sqrt (Real.sin t)*Real.cos (((k:ℝ)+3/2)*t))^2) = 1 := by
  have he : (∫ t in (0:ℝ)..Real.pi, (Real.sqrt (Real.sin t)*Real.cos (((k:ℝ)+3/2)*t))^2) =
      (1/2)*(∫ t in (0:ℝ)..Real.pi, Real.sin t + Real.sin t*Real.cos ((2*(k:ℝ)+3)*t)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le Real.pi_pos.le] at ht
    dsimp only
    rw [mul_pow,Real.sq_sqrt (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)]
    have hh := Real.cos_two_mul (((k:ℝ)+3/2)*t)
    rw [show 2*(((k:ℝ)+3/2)*t)=(2*(k:ℝ)+3)*t by ring] at hh
    linear_combination -(Real.sin t / 2)*hh
  rw [he,intervalIntegral.integral_add (Real.continuous_sin.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),odd_cos_int, integral_sin]
  norm_num

private lemma weighted_monic_unit {k : ℕ} {q : Polynomial ℝ}
    (hdeg : q.natDegree=k) (hmon : q.leadingCoeff=1) :
    Real.pi^2 / (8*4^k) ≤
    ∫ t in (0:ℝ)..Real.pi, (1-Real.cos t)*Real.sin t*(q.eval (Real.cos t))^2 := by
  let F := fun t : ℝ => Real.sin (t/2)*Real.sqrt (Real.sin t)*q.eval (Real.cos t)
  let G := fun t : ℝ => Real.sqrt (Real.sin t)*Real.cos (((k:ℝ)+3/2)*t)
  have hFG := intervalIntegral_cauchy_schwarz Real.pi_pos.le (f:=F) (g:=G)
    (by dsimp [F]; fun_prop) (by dsimp [G]; fun_prop)
  have ha := integral_monic_chebU_inner k q hdeg hmon
  have hb := integral_poly_lt_deg_orthog (k+1) k (by omega) q hdeg.le
  have hfg : (∫ t in (0:ℝ)..Real.pi, F t*G t) = -(Real.pi/(4*(2:ℝ)^k)) := by
    have heq : (∫ t in (0:ℝ)..Real.pi,F t*G t) = 1/2 *
        (∫ t in (0:ℝ)..Real.pi, q.eval (Real.cos t)*Real.sin t*Real.sin (((k+1+1:ℕ):ℝ)*t)
                              - q.eval (Real.cos t)*Real.sin t*Real.sin (((k+1:ℕ):ℝ)*t)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le Real.pi_pos.le] at ht
      have hs := Real.sq_sqrt (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
      have hp := Real.sin_add (((k:ℝ)+3/2)*t) (t/2)
      have hm := Real.sin_sub (((k:ℝ)+3/2)*t) (t/2)
      rw [show (((k:ℝ)+3/2)*t)+t/2 = ((k+1+1:ℕ):ℝ)*t by push_cast;ring] at hp
      rw [show (((k:ℝ)+3/2)*t)-t/2 = ((k+1:ℕ):ℝ)*t by push_cast;ring] at hm
      dsimp [F,G]
      calc
        _ = q.eval (Real.cos t) * (Real.sqrt (Real.sin t))^2 * Real.sin (t/2) *
            Real.cos (((k:ℝ)+3/2)*t) := by ring
        _ = _ := by rw [hs,hp,hm]; ring
    rw [heq,intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),hb,ha]
    ring
  have hF : (∫ t in (0:ℝ)..Real.pi, F t^2) = 1/2 *
      (∫ t in (0:ℝ)..Real.pi, (1-Real.cos t)*Real.sin t*(q.eval (Real.cos t))^2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le Real.pi_pos.le] at ht
    have hh := Real.cos_two_mul_eq_one_sub (t/2)
    rw [show 2*(t/2)=t by ring] at hh
    dsimp [F]; rw [mul_pow,mul_pow,Real.sq_sqrt (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2),hh]
    ring
  have hg : (∫ t in (0:ℝ)..Real.pi, G t^2)=1 := test_norm k
  rw [hfg,hF,hg,mul_one] at hFG
  have h4 : (4:ℝ)^k = ((2:ℝ)^k)^2 := by rw [← pow_mul,mul_comm, pow_mul]; norm_num
  rw [h4]
  calc
    _ = 2 * (-(Real.pi / (4 * (2:ℝ)^k)))^2 := by ring
    _ ≤ _ := by linarith

private lemma monic_disk_bound (k : ℕ) (q : Polynomial ℝ)
    (hdeg : q.natDegree=k) (hmon : q.leadingCoeff=1) :
    (1/9)*(9/4:ℝ)^(2*k) ≤ exp2D (fun x => (q.eval x)^2) := by
  let L : ℝ := 9
  let mid : ℝ := 9/2
  have hL_pos : 0 < L := by norm_num [L]
  set aff : Polynomial ℝ := Polynomial.C (L / 2) * Polynomial.X + Polynomial.C mid
  set qtilde : Polynomial ℝ := Polynomial.C ((2 / L) ^ k) * q.comp aff
  have haff_deg : aff.natDegree = 1 := by
    dsimp [aff]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_C_mul (by positivity), Polynomial.natDegree_X]
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul (by positivity), Polynomial.natDegree_X]
      norm_num
  have haff_lc : aff.leadingCoeff = L / 2 := by
    dsimp [aff]
    rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt]
    · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, mul_one]
    · apply Polynomial.degree_lt_degree
      rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul (by positivity), Polynomial.natDegree_X]
      norm_num
  have hqt_deg : qtilde.natDegree = k := by
    dsimp [qtilde]
    rw [Polynomial.natDegree_C_mul (by positivity), Polynomial.natDegree_comp, hdeg, haff_deg, mul_one]
  have hqt_mon : qtilde.leadingCoeff = 1 := by
    dsimp [qtilde]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_comp (by rw [haff_deg]; norm_num),
      hmon, haff_lc, hdeg, one_mul, ← mul_pow]
    have h1 : (2 / L) * (L / 2) = 1 := by field_simp [hL_pos.ne']
    rw [h1, one_pow]
  have heval : ∀ u : ℝ, (q.eval (mid + (L / 2) * u)) ^ 2 =
      (L / 2) ^ (2 * k) * (qtilde.eval u) ^ 2 := by
    intro u
    have h1 : qtilde.eval u = (2 / L) ^ k * q.eval (mid + (L / 2) * u) := by
      simp [qtilde, aff, add_comm]
    rw [h1, mul_pow, ← mul_assoc, ← pow_mul, mul_comm k 2, ← mul_pow]
    have h2 : (L / 2) * (2 / L) = 1 := by field_simp [hL_pos.ne']
    rw [h2, one_pow, one_mul]
  let F := fun θ : ℝ => mid+(L/2)*Real.cos θ
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a:=(0:ℝ)) (b:=Real.pi) (f:=F) (f':=fun θ => -(L/2)*Real.sin θ)
    (g:=fun x => (9-x)*(q.eval x)^2)
    (fun θ _ => by simpa only [F,mul_neg,neg_mul] using ((Real.hasDerivAt_cos θ).const_mul (L/2)).const_add mid)
    (by fun_prop) (by fun_prop)
  have F0 : F 0=9 := by norm_num [F,mid,L]
  have Fpi : F Real.pi=0 := by norm_num [F,mid,L]
  rw [F0,Fpi,intervalIntegral.integral_symm (0:ℝ) 9] at hsub
  let C : ℝ := (81/4)*(L/2)^(2*k)
  have hi :
      (∫ x in (0:ℝ)..9, (9-x)*(q.eval x)^2) = C *
        (∫ θ in (0:ℝ)..Real.pi, (1-Real.cos θ)*Real.sin θ*(qtilde.eval (Real.cos θ))^2) := by
    have hI : (∫ θ in (0:ℝ)..Real.pi, ((fun x => (9-x)*(q.eval x)^2) ∘ F) θ * (-(L/2)*Real.sin θ)) =
        -C*(∫ θ in (0:ℝ)..Real.pi, (1-Real.cos θ)*Real.sin θ*(qtilde.eval (Real.cos θ))^2) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro θ _
      simp only [Function.comp_apply,F,heval]
      dsimp only [C,L,mid]
      ring
    linarith
  have hW := weighted_disk (g:=fun x=> (q.eval x)^2) (by fun_prop) (fun x=> sq_nonneg _)
  rw [hi] at hW
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hcoef : C*(Real.pi^2/(8*4^k)) = 81/32*Real.pi^2*(9/4:ℝ)^(2*k) := by
    dsimp [C,L]
    have h4 : (4:ℝ)^k = (2:ℝ)^(2*k) := by rw [pow_mul]; norm_num
    rw [h4,show (9/2:ℝ) = (9/4)*2 by norm_num,mul_pow]
    field_simp
    <;> ring
  have hl := mul_le_mul_of_nonneg_left (weighted_monic_unit hqt_deg hqt_mon) hc
  rw [hcoef] at hl
  apply (le_of_mul_le_mul_left (a:=64*Real.pi^2) _ (by positivity))
  have hnon : 0 ≤ Real.pi^2*(9/4:ℝ)^(2*k) := by positivity
  nlinarith only [hW,hl,hnon]
private noncomputable def weight (c : ℝ) (k : ℕ) : ℝ :=
  if k=0 then 1 else c*(9/4:ℝ)^(2*k)

private lemma weight_prod (c : ℝ) (n : ℕ) :
    (∏ k ∈ Finset.range (n+1), weight c k) = c^n*(9/4:ℝ)^(n*(n+1)) := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [Finset.prod_range_succ,ih]
    simp only [weight,Nat.succ_ne_zero, reduceIte]
    rw [show (n+1)*(n+1+1)=n*(n+1)+2*(n+1) by ring,pow_add,pow_succ c]
    ring

private lemma exact_upper (n : ℕ) :
    (a_seq n : ℝ) ≤ 9^n*(9/4:ℝ)^(n^2) := by
  have h1 := Hmat_det_le_prod_monic n monicCheb
    (fun k _ => (monicCheb_deg_lc k).1) (fun k _ => (monicCheb_deg_lc k).2)
  have hpos (k : ℕ) : 0≤exp2D (fun x=>( (monicCheb k).eval x)^2) := by
    have e : exp2D (fun _ => 0)=0 := by simpa using exp2D_const_mul 0 (f:=fun _=>1)
    rw [← e]
    exact exp2D_mono continuous_const (by fun_prop) (fun x _ _ => sq_nonneg _)
  have hbound (k:ℕ) : exp2D (fun x=> ((monicCheb k).eval x)^2) ≤ weight 4 k := by
    by_cases hz : k=0
    · subst k; simp [weight,monicCheb,exp2D_one]
    · rw [weight,if_neg hz]
      have hc := exp2D_const_mul (4*(9/4:ℝ)^(2*k)) (f:=fun _=>1)
      simp only [mul_one,exp2D_one] at hc
      rw [← hc]
      exact exp2D_mono (by fun_prop) continuous_const (fun x hx hy=>monicCheb_sq_le k hx hy)
  have h2 := Finset.prod_le_prod (s:=Finset.range (n+1)) (fun k _=>hpos k) (fun k _=> hbound k)
  rw [weight_prod] at h2
  rw [Hmat_det_eq] at h1
  calc
    _ ≤ 4^n*(9/4:ℝ)^(n*(n+1)) := h1.trans h2
    _ = _ := by
      rw [show n*(n+1)=n^2+n by ring,pow_add]
      rw [show (4:ℝ)^n*((9/4:ℝ)^(n^2)*(9/4:ℝ)^n) =
          ((4:ℝ)^n*(9/4:ℝ)^n)*(9/4:ℝ)^(n^2) by ring, ←mul_pow]
      norm_num

private lemma exact_lower (n : ℕ) :
    (9/4:ℝ)^(n^2)/4^n ≤ (a_seq n : ℝ) := by
  have hc (k : ℕ) : 0 < weight (1/9) k := by unfold weight; split <;> positivity
  have h (k : ℕ) (q : Polynomial ℝ) (hd : q.natDegree=k) (hm : q.leadingCoeff=1) :
      weight (1/9) k ≤ exp2D (fun x => (q.eval x)^2) := by
    by_cases hk : k=0
    · rw [hk] at hd ⊢
      have he := Polynomial.eq_C_of_natDegree_eq_zero hd
      have hzero : q.coeff 0 = 1 := by rw [←hd,Polynomial.coeff_natDegree]; exact hm
      rw [hzero] at he
      rw [he]; simp [weight,exp2D_one]
    · rw [weight,if_neg hk]
      exact monic_disk_bound k q hd hm
  have hI := prod_le_Hmat_det (weight (1/9)) hc h n
  rw [weight_prod,Hmat_det_eq] at hI
  calc
    _ = (1/9:ℝ)^n*(9/4:ℝ)^(n*(n+1)) := by
      rw [show n*(n+1)=n^2+n by ring,pow_add]
      rw [show (1/9:ℝ)^n*((9/4:ℝ)^(n^2)*(9/4:ℝ)^n)=
          (9/4:ℝ)^(n^2)*((1/9:ℝ)^n*(9/4:ℝ)^n) by ring,← mul_pow]
      norm_num [div_pow,div_eq_mul_inv]
    _ ≤ _ := hI

end OMA_A228456_Part2

theorem OMA.solution : OMA.R_oeis_a228456_R1.H1 :=
  fun n => ⟨OMA_A228456_Part2.exact_lower n,OMA_A228456_Part2.exact_upper n⟩
