import OMAStatements.S_mo_266781
import Mathlib

open Finset Polynomial OMA.S_mo_266781

theorem OMA.solution : type_of% @OMA.S_mo_266781.main := by
  intro n
  have hdiff (g h : ℕ → ℂ) : alternating n g - alternating n h =
      ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (weight n k : ℂ) * (g k - h k) := by
    simp only [alternating, mul_sub, sum_sub_distrib]
  refine ⟨?_, ?_, fun δ hδ => ⟨fun g h hh => ?_, ?_⟩⟩
  · let q : ℂ[X] := X + 1
    have he : (q ^ n * (-q + 1) ^ n).coeff n = (q ^ n * (-(X : ℂ[X])) ^ n).coeff n :=
      congrArg (fun p : ℂ[X] => (q ^ n * p ^ n).coeff n) (by dsimp [q]; ring)
    rw [add_pow (-q) 1 n, mul_sum, finsetSum_coeff] at he
    have ht (k : ℕ) : (q ^ n * ((-q) ^ k * 1 ^ (n - k) * (n.choose k : ℂ[X]))).coeff n = (-1 : ℂ) ^ k * weight n k := by
      have hp : q ^ n * ((-q) ^ k * 1 ^ (n - k) * (n.choose k : ℂ[X])) = C ((-1 : ℂ) ^ k * n.choose k) * q ^ (n + k) := by
        simp only [one_pow, mul_one, map_mul, map_pow, map_neg, C_1, C_eq_natCast]
        rw [show -q = -1 * q by ring, mul_pow, pow_add]; ring
      rw [hp, coeff_C_mul, show q = X + 1 from rfl, coeff_X_add_one_pow, Nat.choose_symm_add]
      simp [weight]; ring
    have h1 : (q ^ n * (-(X : ℂ[X])) ^ n).coeff n = (-1 : ℂ) ^ n := by
      rw [show -(X : ℂ[X]) = C (-1) * X by simp, mul_pow, ← map_pow,
        show q ^ n * (C ((-1 : ℂ) ^ n) * X ^ n) = C ((-1 : ℂ) ^ n) * (X ^ n * q ^ n) by ring,
        coeff_C_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
      simp [q, coeff_X_add_one_pow]
    simpa only [ht, h1, alternating, mul_one] using he
  · rw [show (2 : ℝ) ^ n = ∑ k ∈ range (n + 1), (n.choose k : ℝ) by exact_mod_cast (Nat.sum_range_choose n).symm]
    exact sum_le_sum fun k _ => by exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega))
  · rw [hdiff, weightSum, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast, mul_comm δ]
    exact mul_le_mul_of_nonneg_left (hh k (Nat.lt_succ_iff.mp (mem_range.mp hk))) (Nat.cast_nonneg _)
  · refine ⟨fun k => 1 + (-1 : ℂ) ^ k * δ, fun k _ => by simp [Complex.norm_real, abs_of_nonneg hδ], ?_⟩
    rw [hdiff]
    have he : (∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (weight n k : ℂ) * (1 + (-1 : ℂ) ^ k * δ - 1)) =
        ((δ * weightSum n : ℝ) : ℂ) := by
      rw [weightSum, mul_sum]; push_cast
      refine sum_congr rfl fun k _ => ?_
      have hs : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; simp
      linear_combination (δ : ℂ) * weight n k * hs
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hδ (by unfold weightSum; positivity))]
