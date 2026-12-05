import OMAStatements.S_mo_382435
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset Polynomial

namespace OMA.S_mo_382435

private noncomputable def stirlingPoly (j : ℕ) : ℝ[X] :=
  ∑ k ∈ range j, monomial (k + 1)
    ((k.factorial : ℝ) * (j.stirlingSecond (k + 1) : ℝ))

private theorem stirlingPoly_coeff (j k : ℕ) :
    (stirlingPoly j).coeff (k + 1) =
      (k.factorial : ℝ) * (j.stirlingSecond (k + 1) : ℝ) := by
  classical
  rw [stirlingPoly, finsetSum_coeff]
  by_cases hk : k < j
  · rw [Finset.sum_eq_single_of_mem k (mem_range.mpr hk)]
    · simp
    · intro i _ hi
      apply coeff_monomial_of_ne
      exact fun h => hi (Nat.add_right_cancel h.symm)
  · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : j < k + 1)]
    simp only [Nat.cast_zero, mul_zero]
    apply Finset.sum_eq_zero
    intro i hi
    apply coeff_monomial_of_ne
    intro h
    have := mem_range.mp hi
    omega

private noncomputable def differential : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  (LinearMap.mulLeft ℝ (X * (1 + X))).comp derivative

private theorem differential_apply (p : ℝ[X]) :
    differential p = X * (1 + X) * p.derivative := rfl

private theorem differential_stirling (j : ℕ) :
    differential (stirlingPoly (j + 1)) = stirlingPoly (j + 2) := by
  apply Polynomial.ext
  intro k
  rw [differential_apply]
  cases k with
  | zero => simp only [mul_assoc, coeff_X_mul_zero, stirlingPoly, finsetSum_coeff,
      coeff_monomial_succ, sum_const_zero]
  | succ k =>
    rw [show X * (1 + X) * (stirlingPoly (j + 1)).derivative =
        X * (stirlingPoly (j + 1)).derivative +
          X * (X * (stirlingPoly (j + 1)).derivative) by ring,
      coeff_add, coeff_X_mul, coeff_X_mul, coeff_derivative,
      stirlingPoly_coeff, stirlingPoly_coeff, Nat.stirlingSecond_succ_succ (j + 1) k]
    cases k with
    | zero => simp [Nat.stirlingSecond_succ_zero, add_comm]
    | succ k =>
      rw [coeff_X_mul, coeff_derivative, stirlingPoly_coeff, Nat.factorial_succ]
      push_cast
      ring

private noncomputable def weightedStirling (j : ℕ) : ℝ[X] :=
  ((-2 : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ)) • stirlingPoly (j + 1)

private theorem differential_weighted (j : ℕ) :
    (-2 : ℝ) • differential (weightedStirling j) =
      ((j : ℝ) + 2) • weightedStirling (j + 1) := by
  simp only [weightedStirling, LinearMap.map_smul, differential_stirling, smul_smul]
  congr 1
  rw [Nat.factorial_succ (j + 1), pow_succ (-2 : ℝ) (j + 1)]
  push_cast
  field_simp [Nat.factorial_ne_zero]
  ring

private noncomputable def binomialTransform (b : ℕ → ℝ[X]) (n : ℕ) : ℝ[X] :=
  ∑ j ∈ range (n + 1), (n.choose j : ℝ) • b j

private theorem binomialTransform_succ (b : ℕ → ℝ[X]) (n : ℕ) :
    binomialTransform b (n + 1) =
      binomialTransform b n + binomialTransform (fun j => b (j + 1)) n := by
  have hz : (n.choose (n + 1) : ℝ) • b (n + 1) = 0 := by
    simp
  have hbase :
      (∑ j ∈ range (n + 1), (n.choose (j + 1) : ℝ) • b (j + 1)) + b 0 =
        binomialTransform b n := by
    calc
      _ = ∑ j ∈ range (n + 2), (n.choose j : ℝ) • b j := by
        rw [sum_range_succ' (fun j => (n.choose j : ℝ) • b j) (n + 1),
          Nat.choose_zero_right, Nat.cast_one, one_smul]
      _ = _ := by rw [sum_range_succ, hz, add_zero, binomialTransform]
  calc
    binomialTransform b (n + 1) =
        (∑ j ∈ range (n + 1), (n.choose (j + 1) : ℝ) • b (j + 1)) +
          b 0 + binomialTransform (fun j => b (j + 1)) n := by
      unfold binomialTransform
      rw [sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.choose_succ_succ,
        Nat.cast_add, add_smul, sum_add_distrib]
      abel
    _ = _ := by rw [hbase]

private theorem binomialTransform_weight (b : ℕ → ℝ[X]) (n : ℕ) :
    binomialTransform (fun j => ((j : ℝ) + 2) • b j) (n + 1) =
      ((n : ℝ) + 3) • binomialTransform b (n + 1) -
        ((n : ℝ) + 1) • binomialTransform b n := by
  have hz : (n.choose (n + 1) : ℝ) • b (n + 1) = 0 := by
    simp
  unfold binomialTransform
  rw [show (∑ j ∈ range (n + 1), (n.choose j : ℝ) • b j) =
      ∑ j ∈ range (n + 2), (n.choose j : ℝ) • b j by
        rw [sum_range_succ (fun j => (n.choose j : ℝ) • b j) (n + 1), hz, add_zero]]
  rw [smul_sum, smul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  have hle : j ≤ n + 1 := by have := mem_range.mp hj; omega
  have hchoose :
      (n.choose j : ℝ) * ((n : ℝ) + 1) =
        ((n + 1).choose j : ℝ) * ((n : ℝ) + 1 - (j : ℝ)) := by
    exact_mod_cast (Nat.choose_mul_succ_eq n j)
  simp only [smul_smul, ← sub_smul]
  congr 1
  linear_combination hchoose

private theorem binomialTransform_differential (n : ℕ) :
    (-2 : ℝ) • differential (binomialTransform weightedStirling n) =
      binomialTransform (fun j => ((j : ℝ) + 2) • weightedStirling (j + 1)) n := by
  unfold binomialTransform
  rw [map_sum, smul_sum]
  apply sum_congr rfl
  intro j _
  rw [LinearMap.map_smul, smul_comm, differential_weighted]

private theorem binomialTransform_recurrence (n : ℕ) :
    ((n : ℝ) + 3) • binomialTransform weightedStirling (n + 2) =
      (2 * ((n : ℝ) + 2)) • binomialTransform weightedStirling (n + 1) -
        ((n : ℝ) + 1) • binomialTransform weightedStirling n +
        (-2 : ℝ) • differential (binomialTransform weightedStirling (n + 1)) := by
  rw [binomialTransform_differential,
    binomialTransform_weight (fun j => weightedStirling (j + 1))]
  have hnext := binomialTransform_succ weightedStirling (n + 1)
  have hprev := binomialTransform_succ weightedStirling n
  rw [eq_sub_of_add_eq' hnext.symm, eq_sub_of_add_eq' hprev.symm]
  module

private theorem polynomial_first :
    coefficientPolynomial 1 = binomialTransform weightedStirling 0 := by
  simp [coefficientPolynomial, binomialTransform, weightedStirling, stirlingPoly,
    ← C_mul_X_pow_eq_monomial, Nat.stirlingSecond_self, smul_eq_C_mul, map_ofNat]

private theorem two_differential (p : ℝ[X]) :
    (2 : ℝ[X]) * X * (1 + X) * p.derivative = (2 : ℝ) • differential p := by
  simp only [differential_apply, smul_eq_C_mul, map_ofNat, mul_assoc]

private theorem polynomial_second :
    coefficientPolynomial 2 = binomialTransform weightedStirling 1 := by
  have hd := differential_weighted 0
  rw [show weightedStirling 0 = coefficientPolynomial 1 by
    simpa [binomialTransform] using polynomial_first.symm] at hd
  simp only [Nat.cast_zero, zero_add] at hd
  have hs :
      binomialTransform (fun j => weightedStirling (j + 1)) 0 = weightedStirling 1 := by
    simp [binomialTransform]
  rw [binomialTransform_succ, hs, ← polynomial_first]
  calc
    coefficientPolynomial 2 =
        (2 : ℝ)⁻¹ • ((2 : ℝ) • coefficientPolynomial 1 -
          (2 : ℝ) • differential (coefficientPolynomial 1)) := by
      rw [coefficientPolynomial.eq_3 0]
      simp only [Nat.cast_zero, zero_add, mul_one, zero_smul, sub_zero, two_differential]
    _ = _ := by
      rw [sub_eq_add_neg, ← neg_smul, hd]
      module

private theorem polynomial_correct (n : ℕ) :
    coefficientPolynomial (n + 1) = binomialTransform weightedStirling n := by
  induction n using Nat.twoStepInduction with
  | zero => exact polynomial_first
  | one => exact polynomial_second
  | more n hprev hnext =>
    rw [show n + 2 + 1 = (n + 1) + 2 by omega, coefficientPolynomial, hnext, hprev,
      Nat.cast_add, Nat.cast_one, two_differential, sub_eq_add_neg, ← neg_smul]
    have h2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    have h3 : (n : ℝ) + 1 + 2 = (n : ℝ) + 3 := by ring
    have hn : (n : ℝ) + 3 ≠ 0 := by positivity
    rw [h2, h3, ← binomialTransform_recurrence, smul_smul, inv_mul_cancel₀ hn, one_smul]

end OMA.S_mo_382435

open OMA.S_mo_382435 in
theorem OMA.solution : type_of% @OMA.S_mo_382435.main := by
  intro n
  rw [coefficient, polynomial_correct]
  congr 1
  unfold binomialTransform weightedStirling stirlingPoly
  simp only [eval_finsetSum, eval_smul, eval_monomial]
  apply sum_congr rfl
  intro j _
  rw [mul_assoc]
  congr 2
  apply sum_congr rfl
  intro k _
  rw [div_eq_mul_inv, inv_pow]
