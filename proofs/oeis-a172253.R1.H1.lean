import OMAReductions.R_oeis_a172253_R1
-- Step oeis-a172253.R1.H1: hypothesis H1 of reduction oeis-a172253.R1
-- Credit: @muhuuh

/-! With `X = 9^k` and `Q = (X - 1)/4` squarefree: `X - 1 = 4Q`, `Q` is even and prime to `3`, so the
prime factors of `X (X - 1)` are `{3} ∪ primeFactors Q`, those of the squarefree `3Q`; hence the
radical is `3Q = 3 (X - 1)/4`. -/

theorem OMA.solution : OMA.R_oeis_a172253_R1.H1 := by
  intro k hk hsq
  refine ⟨hk, ?_⟩
  show ∏ p ∈ (9 ^ k * (9 ^ k - 1)).primeFactors, p = 3 * (9 ^ k - 1) / 4
  have h9 : 9 ≤ 9 ^ k := by
    calc 9 = 9 ^ 1 := by norm_num
      _ ≤ 9 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h8 : 8 ∣ 9 ^ k - 1 := by
    have h := Nat.sub_dvd_pow_sub_pow 9 1 k
    simpa using h
  have h3 : 3 ∣ 9 ^ k := dvd_pow (by norm_num : 3 ∣ 9) (by omega)
  have hXQ : 9 ^ k - 1 = 4 * ((9 ^ k - 1) / 4) := by omega
  have hQ2 : 2 ∣ (9 ^ k - 1) / 4 := by omega
  have hQ3 : ¬ 3 ∣ (9 ^ k - 1) / 4 := by omega
  have hQ0 : (9 ^ k - 1) / 4 ≠ 0 := by omega
  have hrhs : 3 * (9 ^ k - 1) / 4 = 3 * ((9 ^ k - 1) / 4) := by omega
  generalize hQdef : (9 ^ k - 1) / 4 = Q at hXQ hQ2 hQ3 hQ0 hrhs hsq
  rw [hrhs, hXQ]
  have hsq3 : Squarefree (3 * Q) :=
    Nat.squarefree_mul_iff.mpr ⟨(Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hQ3,
      Nat.prime_three.prime.squarefree, hsq⟩
  have hX : (9 ^ k).primeFactors = {3} := by
    rw [show (9 : ℕ) ^ k = 3 ^ (2 * k) by rw [pow_mul]; norm_num,
      Nat.primeFactors_prime_pow (by omega) Nat.prime_three]
  have h4 : (4 : ℕ).primeFactors = {2} := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]
  have h2Q : 2 ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hQ2, hQ0⟩
  have hX0 : 9 ^ k ≠ 0 := by omega
  have h4Q : 4 * Q ≠ 0 := by omega
  have hpf : (9 ^ k * (4 * Q)).primeFactors = (3 * Q).primeFactors := by
    rw [Nat.primeFactors_mul hX0 h4Q, Nat.primeFactors_mul (by norm_num : (4 : ℕ) ≠ 0) hQ0,
      Nat.primeFactors_mul (by norm_num : (3 : ℕ) ≠ 0) hQ0, hX, h4, Nat.prime_three.primeFactors,
      Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr h2Q)]
  rw [hpf]
  exact Nat.prod_primeFactors_of_squarefree hsq3
