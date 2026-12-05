import OMAStatements.S_oeis_a005377

/-! Disproof of Simon Plouffe's g.f. for OEIS A005377 (in the form matching the terms, coefficient of z^n = a(n+1)).
From the formula: N(4,1..4) = 4, 6, 20, 60, so M(4,1..4) = 4, 10, 30, 90, and N(4,k) ≥ 0 for all k (the term
d = k gives 4^k, the others are at least -(4^0 + ... + 4^(k-1)) > -4^k), so M(4,k) ≥ 90 for k ≥ 4. Hence
r(4,29) = 2, r(4,30) = r(4,31) = 3 and a(29), a(30), a(31) = 44, 46, 49. Multiplying the g.f. identity by (z-1)^2 and
reading the coefficient of z^30 gives a(31) - 2 a(30) + a(29) = 1 on the left and 0 on the right
(z^4 (z^2+1)(z^4-z^2+1) = z^4 + z^10). -/

namespace OMA.P_oeis_a005377

open OMA.S_oeis_a005377 PowerSeries

lemma N_nonneg (k : ℕ) : 0 ≤ N 4 k := by
  unfold N
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  apply mul_nonneg (by positivity)
  rw [← Nat.insert_self_properDivisors (by omega : k ≠ 0),
    Finset.sum_insert Nat.self_notMem_properDivisors, Nat.div_self hk, ArithmeticFunction.moebius_apply_one]
  have hlow : ∀ d ∈ k.properDivisors,
      -(((4 : ℕ) : ℚ) ^ d) ≤ (ArithmeticFunction.moebius (k / d) : ℚ) * ((4 : ℕ) : ℚ) ^ d := by
    intro d _
    have h0 := ArithmeticFunction.abs_moebius_le_one (n := k / d)
    have h1 : (-1 : ℚ) ≤ (ArithmeticFunction.moebius (k / d) : ℚ) := by
      have := (abs_le.mp h0).1; exact_mod_cast this
    have h2 : (0 : ℚ) < ((4 : ℕ) : ℚ) ^ d := by positivity
    have h3 : 0 ≤ ((ArithmeticFunction.moebius (k / d) : ℚ) + 1) * ((4 : ℕ) : ℚ) ^ d :=
      mul_nonneg (by linarith) h2.le
    nlinarith [h3]
  have hsum : -(∑ d ∈ k.properDivisors, ((4 : ℕ) : ℚ) ^ d) ≤
      ∑ d ∈ k.properDivisors, (ArithmeticFunction.moebius (k / d) : ℚ) * ((4 : ℕ) : ℚ) ^ d := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum hlow
  have hsub : ∑ d ∈ k.properDivisors, ((4 : ℕ) : ℚ) ^ d ≤ ∑ d ∈ Finset.range k, ((4 : ℕ) : ℚ) ^ d := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd; exact Finset.mem_range.mpr (Nat.mem_properDivisors.mp hd).2
    · intro _ _ _; positivity
  have hgeom := geom_sum_mul (((4 : ℕ) : ℚ)) k
  have h4 : (0 : ℚ) < ((4 : ℕ) : ℚ) ^ k := by positivity
  push_cast at hsum hsub hgeom h4 ⊢
  nlinarith

lemma mu2 : ArithmeticFunction.moebius 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
lemma mu3 : ArithmeticFunction.moebius 3 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_three
lemma mu4 : ArithmeticFunction.moebius 4 = 0 := by
  have h := ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (show (2 : ℕ) ≠ 0 by norm_num)
  norm_num at h
  exact h

lemma N1 : N 4 1 = 4 := by
  unfold N; simp
lemma N2 : N 4 2 = 6 := by
  unfold N; rw [show Nat.divisors 2 = {1, 2} by decide]; simp [mu2]; norm_num
lemma N3 : N 4 3 = 20 := by
  unfold N; rw [show Nat.divisors 3 = {1, 3} by decide]; simp [mu3]; norm_num
lemma N4 : N 4 4 = 60 := by
  unfold N; rw [show Nat.divisors 4 = {1, 2, 4} by decide]; simp [mu2, mu4]; norm_num

lemma M_succ (n : ℕ) : M 4 (n + 1) = M 4 n + N 4 (n + 1) := by
  unfold M; rw [Finset.sum_Icc_succ_top (by omega)]

lemma M0 : M 4 0 = 0 := by unfold M; simp
lemma M1 : M 4 1 = 4 := by have h := M_succ 0; norm_num at h; rw [h, M0, N1]; norm_num
lemma M2 : M 4 2 = 10 := by have h := M_succ 1; norm_num at h; rw [h, M1, N2]; norm_num
lemma M3 : M 4 3 = 30 := by have h := M_succ 2; norm_num at h; rw [h, M2, N3]; norm_num
lemma M4 : M 4 4 = 90 := by have h := M_succ 3; norm_num at h; rw [h, M3, N4]; norm_num

lemma M_ge (k : ℕ) (hk : 4 ≤ k) : 90 ≤ M 4 k := by
  induction k, hk using Nat.le_induction with
  | base => rw [M4]
  | succ k hk ih => rw [M_succ]; have := N_nonneg (k + 1); linarith

lemma r29 : r 4 29 = 2 := by
  unfold r
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by norm_num, fun _ => by rw [M2]; norm_num, ?_⟩
  intro k hk1 hk2 h
  rcases (show k = 3 ∨ 4 ≤ k by omega) with rfl | h4
  · rw [M3] at h; norm_num at h
  · have := M_ge k h4; push_cast at h; linarith

lemma r30 : r 4 30 = 3 := by
  unfold r
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by norm_num, fun _ => by rw [M3]; norm_num, ?_⟩
  intro k hk1 hk2 h
  have := M_ge k (by omega); push_cast at h; linarith

lemma r31 : r 4 31 = 3 := by
  unfold r
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by norm_num, fun _ => by rw [M3]; norm_num, ?_⟩
  intro k hk1 hk2 h
  have := M_ge k (by omega); push_cast at h; linarith

lemma a29 : a 29 = 44 := by
  unfold a; rw [r29, M2, show Finset.Icc 1 2 = {1, 2} by decide]; simp [N1, N2]; norm_num
lemma a30 : a 30 = 46 := by
  unfold a; rw [r30, M3, show Finset.Icc 1 3 = {1, 2, 3} by decide]; simp [N1, N2, N3]; norm_num
lemma a31 : a 31 = 49 := by
  unfold a; rw [r31, M3, show Finset.Icc 1 3 = {1, 2, 3} by decide]; simp [N1, N2, N3]; norm_num

end OMA.P_oeis_a005377

open OMA.S_oeis_a005377 OMA.P_oeis_a005377 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a005377.main) := by
  intro H
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)] at H
  set F := PowerSeries.mk (fun n => a (n + 1)) with hF
  have e1 : F * (X - 1) ^ 2 = F * X ^ 2 - PowerSeries.C (2 : ℚ) * (F * X ^ 1) + F := by
    simp only [map_ofNat]; ring
  have e2 : (X ^ 4 * (X ^ 2 + 1) * (X ^ 4 - X ^ 2 + 1) : PowerSeries ℚ) = X ^ 4 + X ^ 10 := by ring
  rw [e1, e2] at H
  have h30 := congrArg (PowerSeries.coeff 30) H
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow,
    hF, PowerSeries.coeff_mk] at h30
  norm_num [a29, a30, a31] at h30
