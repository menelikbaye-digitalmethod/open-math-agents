import OMAStatements.S_mo_187377

-- Problem: coefficients of prod_{k >= 1} (1 - q^(k^2)) (MathOverflow 187377)
-- Upstream: formal-conjectures statements/mo-187377.lean (declaration OMA.S_mo_187377.main)
-- Credit: @yhay81
-- Counterexample: the coefficient of q^49 is -2. The partitions of 49 into distinct squares are
-- 49 and 36 + 9 + 4, both with an odd number of parts. Factors with k >= 8 do not change the
-- coefficient of X^49, and the product over k = 1..7 is expanded over the subsets of {1, ..., 7}.

namespace OMA.P187377

open Polynomial

theorem trunc_coeff (p : ℤ[X]) (n m : ℕ) (h : n < m) :
    (p * (1 - X ^ m)).coeff n = p.coeff n := by
  rw [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', if_neg (by omega), sub_zero]

theorem stable (N : ℕ) (hN : 7 ≤ N) :
    (∏ k ∈ Finset.Icc 1 N, (1 - X ^ (k ^ 2) : ℤ[X])).coeff 49 =
      (∏ k ∈ Finset.Icc 1 7, (1 - X ^ (k ^ 2) : ℤ[X])).coeff 49 := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [Finset.prod_Icc_succ_top (by omega), trunc_coeff _ _ _ (by nlinarith), ih]

theorem expandSq (s : Finset ℕ) :
    (∏ k ∈ s, (1 - X ^ (k ^ 2) : ℤ[X])) =
      ∑ t ∈ s.powerset, C ((-1 : ℤ) ^ t.card) * X ^ (∑ i ∈ t, i ^ 2) := by
  rw [Finset.prod_sub]
  simp [Finset.prod_pow_eq_pow_sum]

theorem coeff49 :
    (∏ k ∈ Finset.Icc 1 7, (1 - X ^ (k ^ 2) : ℤ[X])).coeff 49 = -2 := by
  rw [expandSq, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  decide +kernel

end OMA.P187377

open OMA.P187377 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187377.main) := by
  intro h
  have := h 49
  rw [stable 49 (by norm_num), coeff49] at this
  simp at this
