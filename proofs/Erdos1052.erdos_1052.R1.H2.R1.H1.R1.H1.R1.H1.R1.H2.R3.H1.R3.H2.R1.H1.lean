import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R3_H2_R1
-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H1.R3.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H1.R3.H2.R1
-- Credit: @muhuuh

/-!
For odd `a`, `3 ∣ 2 ^ a + 1`, and each prime `p ≡ 2 (mod 3)` gives a factor `3` of `p + 1`, so
`3 ^ (k + 1)` divides the left side, where `k` counts these primes. The right side is `3 ^ 7`
times a number prime to `3`, hence `3 ^ (k + 1) ∣ 3 ^ 7` and `k ≤ 6`.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R3_H2_R1.H1 := by
  intro a P ha hP hbal
  have h3a : 3 ∣ 2 ^ a + 1 := by
    have h := Odd.nat_add_dvd_pow_add_pow 2 1 (Nat.odd_iff.mpr ha)
    rwa [one_pow] at h
  have hQ : 3 ^ (P.filter (fun p => p % 3 = 2)).card ∣ ∏ p ∈ P, (p + 1) := by
    have h1 : (∏ _p ∈ P.filter (fun p => p % 3 = 2), (3 : ℕ)) ∣
        ∏ p ∈ P.filter (fun p => p % 3 = 2), (p + 1) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have := (Finset.mem_filter.mp hp).2
      omega
    rw [Finset.prod_const] at h1
    exact h1.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have hL : 3 ^ ((P.filter (fun p => p % 3 = 2)).card + 1) ∣
      (2 ^ a + 1) * 2188 * ∏ p ∈ P, (p + 1) := by
    rw [pow_succ']
    exact mul_dvd_mul (dvd_mul_of_dvd_left h3a _) hQ
  have hR : 3 ^ ((P.filter (fun p => p % 3 = 2)).card + 1) ∣
      2187 * (2 ^ (a + 1) * ∏ p ∈ P, p) := by
    have heq : 2187 * (2 ^ (a + 1) * ∏ p ∈ P, p) = (2 ^ a + 1) * 2188 * ∏ p ∈ P, (p + 1) := by
      rw [hbal]; ring
    rw [heq]
    exact hL
  have hcop : Nat.Coprime (3 ^ ((P.filter (fun p => p % 3 = 2)).card + 1))
      (2 ^ (a + 1) * ∏ p ∈ P, p) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.pow_right _ (by norm_num)
    · apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes Nat.prime_three (hP p hp).1).mpr (hP p hp).2.symm
  have h7 : 3 ^ ((P.filter (fun p => p % 3 = 2)).card + 1) ∣ 3 ^ 7 := by
    have h := hcop.dvd_of_dvd_mul_right hR
    have h2187 : (2187 : ℕ) = 3 ^ 7 := by norm_num
    rw [h2187] at h
    exact h
  have hle := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 3)).mp h7
  omega
