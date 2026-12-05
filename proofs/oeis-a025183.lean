import OMAStatements.S_oeis_a025183

/-!
The row-coefficient argument follows the related A025184 proof. For this
diagonal, take the coefficient of Xⁿ in X G' − n G, with
G = R(n, X) (1 + X + X²)^(2n−7). The identity `poly_cert` checks the
certificate for the four coefficients of Mathar's recurrence.
-/

namespace A025183Proof

open OMA.S_oeis_a025183 Polynomial

private noncomputable abbrev Q : Polynomial ℤ := 1 + X + X ^ 2

private lemma T_eq_coeff (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    T m k = (Q ^ (m - 1) * (1 + X ^ 2)).coeff k := by
  induction m, hm using Nat.le_induction generalizing k with
  | base =>
    simp only [Nat.sub_self, pow_zero, one_mul, coeff_add, coeff_one, coeff_X_pow]
    unfold T
    by_cases h0 : k = 0
    · subst h0; simp
    · by_cases h2 : k = 2
      · subst h2; simp
      · simp [h0, h2]
  | succ m hm ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hpow : Q ^ (m' + 1 + 1 - 1) * (1 + X ^ 2) =
        (Q ^ (m' + 1 - 1) * (1 + X ^ 2)) * (1 + X + X ^ 2) := by
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
    rw [hpow, mul_add, mul_add, mul_one, coeff_add, coeff_add]
    change T (m' + 1) k + (if 1 ≤ k then T (m' + 1) (k - 1) else 0) +
      (if 2 ≤ k then T (m' + 1) (k - 2) else 0) = _
    rw [ih k]
    congr 1
    · congr 1
      by_cases hk1 : 1 ≤ k
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        simp only [hk1, ↓reduceIte, Nat.add_sub_cancel, coeff_mul_X]
        exact ih j
      · have hk0 : k = 0 := by omega
        subst hk0
        simp
    · by_cases hk2 : 2 ≤ k
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        simp only [hk2, ↓reduceIte, Nat.add_sub_cancel, coeff_mul_X_pow]
        exact ih j
      · simp only [↓reduceIte, coeff_mul_X_pow', hk2]

private lemma a_eq_coeff (n : ℕ) (hn : 1 ≤ n) :
    a n = (Q ^ (2 * n - 2) * (1 + X ^ 2)).coeff n := by
  unfold a
  rw [T_eq_coeff (2 * n - 1) (by omega), show 2 * n - 1 - 1 = 2 * n - 2 by omega]

private lemma coeff_X_mul_derivative_sub (G : Polynomial ℤ) (n : ℕ) :
    (X * derivative G - C (n : ℤ) * G).coeff n = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_sub, mul_comm X, coeff_mul_X, coeff_derivative, coeff_C_mul]
    push_cast
    ring

private lemma derivative_Q : derivative Q = 1 + 2 * X := by
  unfold Q
  simp [derivative_add, derivative_pow]

private def P0 (n : ℤ) := (n - 2) * 9 * n * (10833 * n - 26779) * (3 * n - 4) * (3 * n - 2)
private def P1 (n : ℤ) := (n - 2) * - (3 * (n - 1) * (749757 * n ^ 3 + 509641 * n ^ 2 - 11324756 * n + 13648560))
private def P2 (n : ℤ) := (n - 2) * - (2 * (2 * n - 5) * (4152209 * n ^ 3 - 25903434 * n ^ 2 + 56589136 * n - 40818816))
private def P3 (n : ℤ) := (n - 2) * - (36 * (n - 3) * (85207 * n - 129510) * (2 * n - 5) * (2 * n - 7))

private noncomputable def R (n : ℤ) : Polynomial ℤ :=
  C (-877473 * n ^ 4 + 5678991 * n ^ 3 - 12966264 * n ^ 2 + 12164436 * n - 3856176) +
  C (-3893040 * n ^ 4 + 36783318 * n ^ 3 - 127795962 * n ^ 2 + 194045268 * n - 108884592) * X +
  C (-223945 * n ^ 4 + 14724007 * n ^ 3 - 83297774 * n ^ 2 + 163621016 * n - 109241568) * X ^ 2 +
  C (9187908 * n ^ 4 - 45341688 * n ^ 3 + 50230698 * n ^ 2 + 47706924 * n - 83554752) * X ^ 3 +
  C (22537334 * n ^ 4 - 132508414 * n ^ 3 + 257127328 * n ^ 2 - 165284792 * n - 4359936) * X ^ 4 +
  C (39599821 * n ^ 4 - 258090077 * n ^ 3 + 600645920 * n ^ 2 - 582922972 * n + 187513872) * X ^ 5 +
  C (42927576 * n ^ 4 - 271194396 * n ^ 3 + 603569142 * n ^ 2 - 550093908 * n + 162735024) * X ^ 6 +
  C (39050374 * n ^ 4 - 248387048 * n ^ 3 + 556816844 * n ^ 2 - 513122680 * n + 158323296) * X ^ 7 +
  C (26731095 * n ^ 4 - 162426461 * n ^ 3 + 336873402 * n ^ 2 - 268407400 * n + 60053664) * X ^ 8 +
  C (14188950 * n ^ 4 - 84413952 * n ^ 3 + 167131332 * n ^ 2 - 118307592 * n + 16378272) * X ^ 9 +
  C (5979816 * n ^ 4 - 34411404 * n ^ 3 + 63863076 * n ^ 2 - 37919064 * n) * X ^ 10 +
  C (1657449 * n ^ 4 - 9622017 * n ^ 3 + 18077154 * n ^ 2 - 10925832 * n) * X ^ 11 +
  C (292491 * n ^ 4 - 1698003 * n ^ 3 + 3190086 * n ^ 2 - 1928088 * n) * X ^ 12

private lemma poly_cert (n : ℤ) :
    X * Q * derivative (R n) + (C (2 * n - 7) * X * (1 + 2 * X) - C n * Q) * R n =
      C (P0 n) * (Q ^ 6 * (1 + X ^ 2)) +
      C (P1 n) * (X * (Q ^ 4 * (1 + X ^ 2))) +
      C (P2 n) * (X ^ 2 * (Q ^ 2 * (1 + X ^ 2))) +
      C (P3 n) * (X ^ 3 * (1 + X ^ 2)) := by
  unfold R Q P0 P1 P2 P3
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X, derivative_pow,
    zero_mul, zero_add, mul_one, Nat.cast_ofNat]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_one]
  ring

private lemma coeff_X_pow_mul (k n : ℕ) (hk : k ≤ n) (F : Polynomial ℤ) :
    (X ^ k * F).coeff n = F.coeff (n - k) := by
  rw [mul_comm, coeff_mul_X_pow']
  simp [hk]

private lemma recurrence (n : ℕ) (hn : 4 ≤ n) :
    P0 n * a n + P1 n * a (n - 1) + P2 n * a (n - 2) + P3 n * a (n - 3) = 0 := by
  let G : Polynomial ℤ := R n * Q ^ (2 * n - 7)
  have hG : X * derivative G - C (n : ℤ) * G =
      Q ^ (2 * n - 8) *
        (X * Q * derivative (R n) + (C (2 * (n : ℤ) - 7) * X * (1 + 2 * X) - C (n : ℤ) * Q) * R n) := by
    have hpow : Q ^ (2 * n - 7) = Q ^ (2 * n - 8) * Q := by
      rw [← pow_succ, show 2 * n - 8 + 1 = 2 * n - 7 by omega]
    have hcast : ((2 * n - 7 : ℕ) : ℤ) = 2 * (n : ℤ) - 7 := by omega
    have hder : derivative G =
        derivative (R n) * Q ^ (2 * n - 7) +
        R n * (C (2 * (n : ℤ) - 7) * Q ^ (2 * n - 8) * (1 + 2 * X)) := by
      simp only [G, derivative_mul, derivative_pow, derivative_Q,
        show 2 * n - 7 - 1 = 2 * n - 8 by omega, hcast]
    rw [hder]
    dsimp only [G]
    rw [hpow]
    ring
  rw [poly_cert (n : ℤ)] at hG
  have hzero : (X * derivative G - C (n : ℤ) * G).coeff n = 0 := coeff_X_mul_derivative_sub G n
  rw [hG] at hzero
  have hQ0 : Q ^ (2 * n - 8) * Q ^ 6 = Q ^ (2 * n - 2) := by
    rw [← pow_add, show 2 * n - 8 + 6 = 2 * n - 2 by omega]
  have hQ1 : Q ^ (2 * n - 8) * Q ^ 4 = Q ^ (2 * (n - 1) - 2) := by
    rw [← pow_add, show 2 * n - 8 + 4 = 2 * (n - 1) - 2 by omega]
  have hQ2 : Q ^ (2 * n - 8) * Q ^ 2 = Q ^ (2 * (n - 2) - 2) := by
    rw [← pow_add, show 2 * n - 8 + 2 = 2 * (n - 2) - 2 by omega]
  have hQ3 : Q ^ (2 * n - 8) = Q ^ (2 * (n - 3) - 2) := by
    congr 1; omega
  have hexpand :
      Q ^ (2 * n - 8) *
        (C (P0 n) * (Q ^ 6 * (1 + X ^ 2)) +
         C (P1 n) * (X * (Q ^ 4 * (1 + X ^ 2))) +
         C (P2 n) * (X ^ 2 * (Q ^ 2 * (1 + X ^ 2))) +
         C (P3 n) * (X ^ 3 * (1 + X ^ 2))) =
      C (P0 n) * (Q ^ (2 * n - 2) * (1 + X ^ 2)) +
      C (P1 n) * (X ^ 1 * (Q ^ (2 * (n - 1) - 2) * (1 + X ^ 2))) +
      C (P2 n) * (X ^ 2 * (Q ^ (2 * (n - 2) - 2) * (1 + X ^ 2))) +
      C (P3 n) * (X ^ 3 * (Q ^ (2 * (n - 3) - 2) * (1 + X ^ 2))) := by
    rw [← hQ0, ← hQ1, ← hQ2, ← hQ3]
    ring
  rw [hexpand] at hzero
  simp only [coeff_add, coeff_C_mul] at hzero
  rw [coeff_X_pow_mul 1 n (by omega), coeff_X_pow_mul 2 n (by omega),
      coeff_X_pow_mul 3 n (by omega)] at hzero
  rw [← a_eq_coeff n (by omega), ← a_eq_coeff (n - 1) (by omega),
      ← a_eq_coeff (n - 2) (by omega), ← a_eq_coeff (n - 3) (by omega)] at hzero
  exact hzero

end A025183Proof

open A025183Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a025183.main := by
  intro n hn
  have h := recurrence n hn
  unfold P0 P1 P2 P3 at h
  by_contra hne
  apply (mul_ne_zero (show (n : ℤ) - 2 ≠ 0 by omega) hne)
  linear_combination h
