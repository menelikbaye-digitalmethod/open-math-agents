import OMAStatements.S_oeis_a196837

namespace OEIS196837Proof

open Polynomial

private noncomputable def Q (n : ℕ) : ℤ[X] :=
  ∏ k ∈ Finset.Icc 1 n, (1 - (k : ℤ) • X)

private noncomputable def R (n : ℕ) : ℤ[X] :=
  ∏ j ∈ Finset.range n, (X - C (j : ℤ))

private lemma Q_succ (n : ℕ) : Q (n + 1) = (1 - ((n + 1 : ℕ) : ℤ) • X) * Q n := by
  dsimp [Q]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
  rw [hIcc, Finset.prod_insert hnot]
  push_cast
  rfl

private lemma coeff_Q_gt {n k : ℕ} (hk : n < k) : (Q n).coeff k = 0 := by
  induction n generalizing k with
  | zero =>
    have h0 : Q 0 = 1 := by simp [Q]
    rw [h0, coeff_one, if_neg (by omega)]
  | succ n ih =>
    rw [Q_succ, sub_mul, one_mul, coeff_sub]
    have hsm : ((n + 1 : ℕ) : ℤ) • X * Q n = C ((n + 1 : ℕ) : ℤ) * (X * Q n) := by
      rw [smul_eq_C_mul, mul_assoc]
    rw [hsm, coeff_C_mul, ih (by omega), zero_sub, neg_eq_zero]
    rcases k with _ | k
    · omega
    · rw [coeff_X_mul]
      exact mul_eq_zero_of_right _ (ih (by omega))

private lemma coeff_R_gt {n k : ℕ} (hk : n < k) : (R n).coeff k = 0 := by
  induction n generalizing k with
  | zero =>
    have h0 : R 0 = 1 := by simp [R]
    rw [h0, coeff_one, if_neg (by omega)]
  | succ n ih =>
    dsimp [R] at ih ⊢
    rw [Finset.prod_range_succ, mul_sub, coeff_sub]
    rcases k with _ | k
    · omega
    · rw [coeff_mul_X, coeff_mul_C, ih (by omega), ih (by omega), zero_mul, sub_zero]

private lemma coeff_zero_R_succ (n : ℕ) : (R (n + 1)).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero]
  dsimp [R]
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos n)) (by simp)

private lemma coeff_Q_eq_coeff_R (n m : ℕ) (hm : m ≤ n) :
    (Q n).coeff m = (R (n + 1)).coeff (n + 1 - m) := by
  induction n generalizing m with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    have hQ : Q 0 = 1 := by simp [Q]
    have hR : R 1 = X := by simp [R]
    rw [hQ, hR]
    simp
  | succ n ih =>
    have hR_succ : R (n + 2) = R (n + 1) * (X - C ((n + 1 : ℕ) : ℤ)) := by
      dsimp [R]; exact Finset.prod_range_succ _ (n + 1)
    have hQ_s : (Q (n + 1)).coeff m =
        (Q n).coeff m - ((n + 1 : ℕ) : ℤ) * (if m = 0 then 0 else (Q n).coeff (m - 1)) := by
      rw [Q_succ, sub_mul, one_mul, coeff_sub]
      congr 1
      have hsm : ((n + 1 : ℕ) : ℤ) • X * Q n = C ((n + 1 : ℕ) : ℤ) * (X * Q n) := by
        rw [smul_eq_C_mul, mul_assoc]
      rw [hsm, coeff_C_mul]
      rcases m with _ | m
      · simp
      · simp [coeff_X_mul]
    have hR_s : (R (n + 2)).coeff (n + 2 - m) =
        (if m = n + 1 then 0 else (R (n + 1)).coeff (n + 1 - m)) -
          ((n + 1 : ℕ) : ℤ) * (R (n + 1)).coeff (n + 2 - m) := by
      rw [hR_succ, mul_sub, coeff_sub, coeff_mul_C]
      congr 1
      · by_cases hm1 : m = n + 1
        · subst hm1
          rw [if_pos rfl, show n + 2 - (n + 1) = 1 by omega, coeff_mul_X, coeff_zero_R_succ]
        · rw [if_neg hm1]
          have hpos : n + 2 - m = (n + 1 - m) + 1 := by omega
          rw [hpos, coeff_mul_X]
      · ring
    rw [hQ_s, hR_s]
    by_cases hm0 : m = 0
    · subst hm0
      have hne0 : (0 : ℕ) ≠ n + 1 := by omega
      simp only [ite_true, mul_zero, sub_zero, hne0, ite_false, Nat.sub_zero]
      have hgt : (R (n + 1)).coeff (n + 2) = 0 := coeff_R_gt (by omega)
      rw [hgt, mul_zero, sub_zero]
      exact ih 0 (Nat.zero_le n)
    · by_cases hm1 : m = n + 1
      · subst hm1
        simp only [hm0, ite_false, ite_true, zero_sub]
        have hgt : (Q n).coeff (n + 1) = 0 := coeff_Q_gt (by omega)
        have hsub1 : n + 2 - (n + 1) = 1 := by omega
        rw [hgt, zero_sub, hsub1, Nat.add_sub_cancel, ih n le_rfl, show n + 1 - n = 1 by omega]
      · simp only [hm0, hm1, ite_false]
        have hsub1 : n + 2 - m = n + 1 - (m - 1) := by omega
        rw [ih m (by omega), hsub1, ih (m - 1) (by omega)]

private lemma P_eq_sub_X_mul_deriv (n : ℕ) :
    OMA.S_oeis_a196837.P n = (n : ℤ) • Q n - X * Polynomial.derivative (Q n) := by
  dsimp [OMA.S_oeis_a196837.P, Q]
  rw [Polynomial.derivative_prod_finset, Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.Icc 1 n,
      (X : ℤ[X]) * ((∏ k ∈ (Finset.Icc 1 n).erase j, ((1 : ℤ[X]) - (k : ℤ) • X)) *
        Polynomial.derivative ((1 : ℤ[X]) - (j : ℤ) • X)) =
      (∏ k ∈ Finset.Icc 1 n, ((1 : ℤ[X]) - (k : ℤ) • X)) -
        ∏ k ∈ (Finset.Icc 1 n).erase j, ((1 : ℤ[X]) - (k : ℤ) • X) := by
    intro j hj
    have hd : Polynomial.derivative (1 - (j : ℤ) • X) = -C (j : ℤ) := by
      rw [derivative_sub, derivative_one, zero_sub, smul_eq_C_mul, derivative_C_mul, derivative_X,
        mul_one]
    have hmul : (X : ℤ[X]) * ((∏ k ∈ (Finset.Icc 1 n).erase j, ((1 : ℤ[X]) - (k : ℤ) • X)) *
        (-C (j : ℤ))) = (((1 : ℤ[X]) - (j : ℤ) • X) - 1) *
        ∏ k ∈ (Finset.Icc 1 n).erase j, ((1 : ℤ[X]) - (k : ℤ) • X) := by
      rw [smul_eq_C_mul]; ring
    rw [hd, hmul, sub_mul, one_mul,
      Finset.mul_prod_erase (Finset.Icc 1 n) (fun k => ((1 : ℤ[X]) - (k : ℤ) • X)) hj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
    show n + 1 - 1 = n by omega, nsmul_eq_mul, zsmul_eq_mul, Int.cast_natCast, sub_sub_cancel]

private lemma coeff_X_mul_deriv (p : ℤ[X]) (m : ℕ) :
    (X * Polynomial.derivative p).coeff m = (m : ℤ) * p.coeff m := by
  rcases m with _ | m
  · simp
  · rw [coeff_X_mul, coeff_derivative, mul_comm]
    push_cast
    rfl

private theorem main_proof : ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, m < n →
    OMA.S_oeis_a196837.T n m =
      ((n : ℤ) - (m : ℤ)) * OMA.S_oeis_a196837.s1 (n + 1) (n + 1 - m) := by
  intro n _ m hm
  dsimp [OMA.S_oeis_a196837.T, OMA.S_oeis_a196837.s1]
  rw [P_eq_sub_X_mul_deriv, coeff_sub, coeff_smul, coeff_X_mul_deriv, smul_eq_mul,
    ← sub_mul, coeff_Q_eq_coeff_R n m hm.le]
  rfl

end OEIS196837Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a196837.main := OEIS196837Proof.main_proof
