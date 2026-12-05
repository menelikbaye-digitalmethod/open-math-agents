import OMAStatements.S_oeis_a078534
import Mathlib

namespace OMA.P_oeis_a078534

open PowerSeries

private lemma coeff_X_mul_deriv (F : PowerSeries ℚ) (r : ℕ) :
    coeff r (X * derivative ℚ F) = (r : ℚ) * coeff r F := by
  cases r with
  | zero => simp
  | succ r =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast; ring

private lemma mul_coeff_pow_mul_X_deriv (A : PowerSeries ℚ) (k r : ℕ) :
    (k : ℚ) * coeff r (A ^ (k - 1) * (X * derivative ℚ A)) = (r : ℚ) * coeff r (A ^ k) := by
  have h1 : (k : PowerSeries ℚ) * (A ^ (k - 1) * (X * derivative ℚ A)) =
      X * derivative ℚ (A ^ k) := by
    rw [derivative_pow]; ring
  have h2 := congr_arg (coeff r) h1
  rw [show (k : PowerSeries ℚ) = C (k : ℚ) by simp, coeff_C_mul, coeff_X_mul_deriv] at h2
  exact h2

private lemma prod_add_two (k : ℕ) :
    ∏ j ∈ Finset.range k, ((j + 2 : ℕ) : ℚ) = ((k + 1).factorial : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ (k + 1)]
    push_cast; ring

private lemma two_mul_prod_add_three (k : ℕ) :
    2 * ∏ j ∈ Finset.range k, ((j + 3 : ℕ) : ℚ) = ((k + 2).factorial : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, Nat.factorial_succ (k + 2)]
    push_cast; ring

private lemma prove_a078534 (n : ℕ) (hn : 2 ≤ n) (A : PowerSeries ℚ)
    (hA0 : coeff 0 A = 1) (hEq : A ^ n - (n : PowerSeries ℚ) ^ 2 * X * A ^ (n + 1) = 1) :
    coeff (n - 1) A = (n : ℚ) ^ (2 * n - 3) ∧ coeff (2 * n - 1) A = (n : ℚ) ^ (4 * n - 2) := by
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hAn : (n : PowerSeries ℚ) ^ 2 * X * A ^ (n + 1) = A ^ n - 1 := by linear_combination -hEq
  have hderiv : ((n + 1 : PowerSeries ℚ) - A ^ n) * (X * derivative ℚ A) = A ^ (n + 1) - A := by
    have hd := congr_arg (derivative ℚ) hEq
    have hdC : derivative ℚ ((n : PowerSeries ℚ) ^ 2) = 0 := by
      rw [show (n : PowerSeries ℚ) ^ 2 = C ((n : ℚ) ^ 2) by simp, derivative_C]
    simp only [map_sub, Derivation.map_one_eq_zero, derivative_pow, Derivation.leibniz,
      smul_eq_mul, hdC, mul_zero, add_zero, derivative_X, mul_one, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one] at hd
    have hpow : A ^ (n - 1) * A = A ^ n := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hmul := congr_arg (fun F => X * A * F) hd
    rw [mul_zero, pow_succ] at hmul
    have hAn' : (n : PowerSeries ℚ) ^ 2 * X * (A ^ n * A) = A ^ n - 1 := by rwa [← pow_succ]
    rw [pow_succ]
    linear_combination hmul - ((n : PowerSeries ℚ) * X * derivative ℚ A) * hpow
      + (A + ((n : PowerSeries ℚ) + 1) * (X * derivative ℚ A)) * hAn'
  have hrel1 : ∀ m r : ℕ, 1 ≤ m →
      ((m + n : ℕ) : ℚ) * ((m : ℚ) + ((n + 1 : ℕ) : ℚ) * (r : ℚ)) * coeff r (A ^ m) =
        (m : ℚ) * ((m + n + r : ℕ) : ℚ) * coeff r (A ^ (m + n)) := by
    intro m r hm
    have hmul := congr_arg (fun F => coeff r (A ^ (m - 1) * F)) hderiv
    have h1 : A ^ (m - 1) * (((n + 1 : PowerSeries ℚ) - A ^ n) * (X * derivative ℚ A)) =
        C ((n + 1 : ℕ) : ℚ) * (A ^ (m - 1) * (X * derivative ℚ A)) -
          A ^ (m + n - 1) * (X * derivative ℚ A) := by
      have hpow : A ^ (m - 1) * A ^ n = A ^ (m + n - 1) := by
        rw [← pow_add, show m - 1 + n = m + n - 1 by omega]
      rw [show (n + 1 : PowerSeries ℚ) = C ((n + 1 : ℕ) : ℚ) by simp]
      linear_combination -(X * derivative ℚ A) * hpow
    have h2 : A ^ (m - 1) * (A ^ (n + 1) - A) = A ^ (m + n) - A ^ m := by
      rw [mul_sub, ← pow_add, ← pow_succ, show m - 1 + (n + 1) = m + n by omega,
        Nat.sub_add_cancel hm]
    rw [h1, h2, map_sub, coeff_C_mul, map_sub] at hmul
    have hc1 := mul_coeff_pow_mul_X_deriv A m r
    have hc2 := mul_coeff_pow_mul_X_deriv A (m + n) r
    push_cast at hmul hc1 hc2 ⊢
    linear_combination (m : ℚ) * ((m : ℚ) + n) * hmul
      - ((m : ℚ) + n) * ((n : ℚ) + 1) * hc1 + (m : ℚ) * hc2
  have hrel2 : ∀ m r : ℕ,
      coeff (r + 1) (A ^ (m + n)) - coeff (r + 1) (A ^ m) =
        (n : ℚ) ^ 2 * coeff r (A ^ (m + n + 1)) := by
    intro m r
    have h := congr_arg (fun F => coeff (r + 1) (A ^ m * F)) hAn
    have hL : A ^ m * ((n : PowerSeries ℚ) ^ 2 * X * A ^ (n + 1)) =
        C ((n : ℚ) ^ 2) * (X * A ^ (m + n + 1)) := by
      rw [show (n : PowerSeries ℚ) ^ 2 = C ((n : ℚ) ^ 2) by simp]
      have : A ^ m * A ^ (n + 1) = A ^ (m + n + 1) := by rw [← pow_add, add_assoc]
      linear_combination C ((n : ℚ) ^ 2) * X * this
    have hR : A ^ m * (A ^ n - 1) = A ^ (m + n) - A ^ m := by rw [mul_sub, mul_one, ← pow_add]
    rw [hL, hR, coeff_C_mul, coeff_succ_X_mul, map_sub] at h
    exact h.symm
  have hrec : ∀ m r : ℕ, 1 ≤ m →
      ((r + 1 : ℕ) : ℚ) * ((m + n + 1 : ℕ) : ℚ) * coeff (r + 1) (A ^ m) =
        (n : ℚ) * (m : ℚ) * ((m + n + r + 1 : ℕ) : ℚ) * coeff r (A ^ (m + n + 1)) := by
    intro m r hm
    apply mul_left_cancel₀ hn0
    have h1 := hrel1 m (r + 1) hm
    have h2 := hrel2 m r
    push_cast at h1 h2 ⊢
    linear_combination h1 + (m : ℚ) * ((m : ℚ) + n + r + 1) * h2
  have hclosed : ∀ r m : ℕ, 1 ≤ m →
      (r.factorial : ℚ) * ((m + r * (n + 1) : ℕ) : ℚ) * coeff r (A ^ m) =
        (m : ℚ) * (n : ℚ) ^ r * ∏ j ∈ Finset.range r, ((m + r + (j + 1) * n : ℕ) : ℚ) := by
    intro r
    induction r with
    | zero =>
      intro m _
      have hc0 : coeff 0 (A ^ m) = 1 := by
        rw [coeff_zero_eq_constantCoeff, map_pow, ← coeff_zero_eq_constantCoeff, hA0, one_pow]
      simp [hc0]
    | succ r ih =>
      intro m hm
      have hmn1 : ((m + n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hmn1
      have hih := ih (m + n + 1) (by omega)
      have hstep := hrec m r hm
      have hprod : ∏ j ∈ Finset.range (r + 1), ((m + (r + 1) + (j + 1) * n : ℕ) : ℚ) =
          ((m + n + r + 1 : ℕ) : ℚ) *
            ∏ j ∈ Finset.range r, ((m + n + 1 + r + (j + 1) * n : ℕ) : ℚ) := by
        rw [Finset.prod_range_succ', mul_comm]
        congr 1
        · congr 1; omega
        · refine Finset.prod_congr rfl fun j _ => ?_
          congr 1; ring
      rw [hprod, Nat.factorial_succ, pow_succ]
      have hlin : ((m + (r + 1) * (n + 1) : ℕ) : ℚ) = ((m + n + 1 + r * (n + 1) : ℕ) : ℚ) := by
        congr 1; ring
      rw [hlin]
      push_cast at hstep hih ⊢
      linear_combination (r.factorial : ℚ) * ((m : ℚ) + n + 1 + r * (n + 1)) * hstep
        + (n : ℚ) * (m : ℚ) * ((m : ℚ) + n + r + 1) * hih
  constructor
  · have h := hclosed (n - 1) 1 le_rfl
    rw [pow_one] at h
    have hprod : ∏ j ∈ Finset.range (n - 1), ((1 + (n - 1) + (j + 1) * n : ℕ) : ℚ) =
        (n : ℚ) ^ (n - 1) * (n.factorial : ℚ) := by
      have heq : ∏ j ∈ Finset.range (n - 1), ((1 + (n - 1) + (j + 1) * n : ℕ) : ℚ) =
          ∏ j ∈ Finset.range (n - 1), ((n : ℚ) * ((j + 2 : ℕ) : ℚ)) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        have hnat : 1 + (n - 1) + (j + 1) * n = n * (j + 2) := by
          rw [Nat.add_sub_of_le (by omega)]; ring
        rw [hnat, Nat.cast_mul]
      rw [heq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, prod_add_two,
        Nat.sub_add_cancel (by omega)]
    rw [hprod, show 1 + (n - 1) * (n + 1) = n ^ 2 by zify [show 1 ≤ n by omega]; ring,
      show n.factorial = n * (n - 1).factorial by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ n by omega)]
        rw [Nat.factorial_succ, Nat.sub_add_cancel (by omega)]] at h
    have hden : ((n - 1).factorial : ℚ) * (n : ℚ) ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hden
    have hpow : (n : ℚ) ^ 2 * (n : ℚ) ^ (2 * n - 3) = (n : ℚ) ^ (n - 1) * (n : ℚ) ^ (n - 1) * n := by
      rw [← pow_add, ← pow_add, ← pow_succ]
      congr 1; omega
    push_cast at h ⊢
    linear_combination h - ((n - 1).factorial : ℚ) * hpow
  · have h := hclosed (2 * n - 1) 1 le_rfl
    rw [pow_one, Nat.cast_one, one_mul] at h
    have hprod : 2 * ∏ j ∈ Finset.range (2 * n - 1), ((1 + (2 * n - 1) + (j + 1) * n : ℕ) : ℚ) =
        (n : ℚ) ^ (2 * n - 1) * ((2 * n + 1).factorial : ℚ) := by
      have heq : ∏ j ∈ Finset.range (2 * n - 1), ((1 + (2 * n - 1) + (j + 1) * n : ℕ) : ℚ) =
          ∏ j ∈ Finset.range (2 * n - 1), ((n : ℚ) * ((j + 3 : ℕ) : ℚ)) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        have hnat : 1 + (2 * n - 1) + (j + 1) * n = n * (j + 3) := by
          rw [Nat.add_sub_of_le (by omega)]; ring
        rw [hnat, Nat.cast_mul]
      rw [heq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        mul_left_comm, two_mul_prod_add_three, show 2 * n - 1 + 2 = 2 * n + 1 by omega]
    have hfac : (2 * n + 1).factorial = (2 * n + 1) * (2 * n) * (2 * n - 1).factorial := by
      rw [Nat.factorial_succ, show (2 * n).factorial = (2 * n) * (2 * n - 1).factorial by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ 2 * n by omega)]
        rw [Nat.factorial_succ, Nat.sub_add_cancel (by omega)]]
      ring
    have hcoef : 1 + (2 * n - 1) * (n + 1) = n * (2 * n + 1) := by
      zify [show 1 ≤ 2 * n by omega]; ring
    have hden : 2 * ((2 * n - 1).factorial : ℚ) * ((n * (2 * n + 1) : ℕ) : ℚ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hden
    have hpow : (n : ℚ) ^ (4 * n - 2) = (n : ℚ) ^ (2 * n - 1) * (n : ℚ) ^ (2 * n - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hcoef] at h
    have h2 := congr_arg (2 * ·) h
    rw [show 2 * ((n : ℚ) ^ (2 * n - 1) *
        ∏ j ∈ Finset.range (2 * n - 1), ((1 + (2 * n - 1) + (j + 1) * n : ℕ) : ℚ)) =
        (n : ℚ) ^ (2 * n - 1) *
          (2 * ∏ j ∈ Finset.range (2 * n - 1), ((1 + (2 * n - 1) + (j + 1) * n : ℕ) : ℚ)) by ring,
      hprod, hfac] at h2
    push_cast at h2 ⊢
    linear_combination h2 - 2 * ((2 * n - 1).factorial : ℚ) * (n : ℚ) * (2 * (n : ℚ) + 1) * hpow

end OMA.P_oeis_a078534

theorem OMA.solution : type_of% @OMA.S_oeis_a078534.main :=
  OMA.P_oeis_a078534.prove_a078534
