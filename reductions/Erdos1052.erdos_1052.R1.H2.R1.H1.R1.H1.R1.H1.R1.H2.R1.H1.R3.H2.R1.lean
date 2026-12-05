import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R3.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R3.H2
-- Credit: @muhuuh

/-!
Compare the 2-adic and 3-adic valuations of the two sides of the balance equation.

Since `a ≡ 5 (mod 6)`, `2^a + 1 ≡ 6 (mod 9)`, so `3` divides `2^a + 1` exactly once. The right
side carries `3^5`, and primes `p ≡ 1 (mod 3)` of `P` contribute no factor `3` to `p + 1`.
Hence the primes `p ≡ 2 (mod 3)` of `P` carry exactly four factors of `3` in total, so there
are between one and four of them. At `2`, the values `v₂(p + 1)` over `P` sum to `a - 7`.

Both facts are passed on. The pieces split on the number of primes `p ≡ 2 (mod 3)` in `P`:
at most two (`H1`), or three or four (`H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R1

open Finset

/-- At most two primes `p ≡ 2 (mod 3)` in `P`; they carry four factors of `3`. -/
def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 5 →
    (∑ p ∈ P, (p + 1).factorization 2) + 7 = a →
    (∑ p ∈ P.filter (fun p => p % 3 = 2), (p + 1).factorization 3) = 4 →
    (P.filter (fun p => p % 3 = 2)).card ≤ 2 → False

/-- Three or four primes `p ≡ 2 (mod 3)` in `P`; they carry four factors of `3`. -/
def H2 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 5 →
    (∑ p ∈ P, (p + 1).factorization 2) + 7 = a →
    (∑ p ∈ P.filter (fun p => p % 3 = 2), (p + 1).factorization 3) = 4 →
    3 ≤ (P.filter (fun p => p % 3 = 2)).card →
    (P.filter (fun p => p % 3 = 2)).card ≤ 4 → False

private lemma mod_nine {a : ℕ} (hmod : a % 6 = 5) : (2 ^ a + 1) % 9 = 6 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 6 * k + 5 := ⟨a / 6, by omega⟩
  rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

private lemma fac_three_of_mod_nine {N : ℕ} (h : N % 9 = 6) : N.factorization 3 = 1 := by
  have hne : N ≠ 0 := by omega
  have h1 : 3 ^ 1 ∣ N := by norm_num; omega
  have h2 : ¬ 3 ^ 2 ∣ N := by norm_num; omega
  rw [Nat.prime_three.pow_dvd_iff_le_factorization hne] at h1 h2
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3.H2 := by
  intro h1 h2 a P ha hbig hP E hlarge hmod
  have hPne : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
  have hP1ne : ∀ p ∈ P, p + 1 ≠ 0 := fun p _ => Nat.succ_ne_zero p
  have hA : 2 ^ a + 1 ≠ 0 := by positivity
  have hB : 2 ^ (a + 1) ≠ 0 := by positivity
  have hprod1 : (∏ p ∈ P, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP1ne
  have hprod : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hPne
  have hfacL : ∀ r, ((2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1))).factorization r =
      (2 ^ a + 1).factorization r + (256 : ℕ).factorization r +
        ∑ p ∈ P, (p + 1).factorization r := by
    intro r
    rw [Nat.factorization_mul (by positivity) hprod1, Nat.factorization_mul hA (by norm_num),
      Nat.factorization_prod hP1ne]
    simp [Finsupp.coe_finset_sum, Finset.sum_apply]
  have hfacR : ∀ r, (2 ^ (a + 1) * 243 * (∏ p ∈ P, p)).factorization r =
      (2 ^ (a + 1)).factorization r + (243 : ℕ).factorization r +
        ∑ p ∈ P, p.factorization r := by
    intro r
    rw [Nat.factorization_mul (by positivity) hprod, Nat.factorization_mul hB (by norm_num),
      Nat.factorization_prod hPne]
    simp [Finsupp.coe_finset_sum, Finset.sum_apply]
  -- valuations at 3
  have E3 : ((2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1))).factorization 3 =
      (2 ^ (a + 1) * 243 * (∏ p ∈ P, p)).factorization 3 := by rw [E]
  have v3A : (2 ^ a + 1).factorization 3 = 1 := fac_three_of_mod_nine (mod_nine hmod)
  have v3C : (256 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have v3B : (2 ^ (a + 1)).factorization 3 = 0 := by
    simp [Nat.factorization_pow, Nat.prime_two.factorization]
  have v3D : (243 : ℕ).factorization 3 = 5 := by
    rw [show (243 : ℕ) = 3 ^ 5 by norm_num, Nat.factorization_pow, Nat.prime_three.factorization]
    simp
  have v3p : ∑ p ∈ P, p.factorization 3 = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h3
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp h3
    have := (hP p hp).2.1
    omega
  rw [hfacL, hfacR, v3A, v3B, v3C, v3D, v3p] at E3
  have S3 : ∑ p ∈ P, (p + 1).factorization 3 = 4 := by omega
  have hres : ∀ p ∈ P, p % 3 = 1 ∨ p % 3 = 2 := by
    intro p hp
    have hpp := (hP p hp).1
    have h3 := (hP p hp).2.1
    have : ¬ 3 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp h
      omega
    omega
  have S3' : ∑ p ∈ P.filter (fun p => p % 3 = 2), (p + 1).factorization 3 = 4 := by
    rw [Finset.sum_filter_of_ne]
    · exact S3
    · intro p hp hne
      rcases hres p hp with h | h
      · exact absurd (Nat.factorization_eq_zero_of_not_dvd (by omega)) hne
      · exact h
  have hge : ∀ p ∈ P.filter (fun p => p % 3 = 2), 1 ≤ (p + 1).factorization 3 := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [← Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)]
    norm_num
    omega
  have hcard : (P.filter (fun p => p % 3 = 2)).card ≤ 4 := by
    have := Finset.card_nsmul_le_sum (P.filter (fun p => p % 3 = 2))
      (fun p => (p + 1).factorization 3) 1 hge
    rw [smul_eq_mul, mul_one] at this
    omega
  -- valuations at 2
  have E2 : ((2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1))).factorization 2 =
      (2 ^ (a + 1) * 243 * (∏ p ∈ P, p)).factorization 2 := by rw [E]
  have v2A : (2 ^ a + 1).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.ne_zero
    exact (Nat.dvd_add_right h2a).not.mpr (by norm_num)
  have v2C : (256 : ℕ).factorization 2 = 8 := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, Nat.factorization_pow, Nat.prime_two.factorization]
    simp
  have v2B : (2 ^ (a + 1)).factorization 2 = a + 1 := by
    simp [Nat.factorization_pow, Nat.prime_two.factorization]
  have v2D : (243 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have v2p : ∑ p ∈ P, p.factorization 2 = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h2
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp h2
    have := (hP p hp).2.1
    omega
  rw [hfacL, hfacR, v2A, v2B, v2C, v2D, v2p] at E2
  have S2 : (∑ p ∈ P, (p + 1).factorization 2) + 7 = a := by omega
  by_cases hc : (P.filter (fun p => p % 3 = 2)).card ≤ 2
  · exact h1 a P ha hbig hP E hlarge hmod S2 S3' hc
  · exact h2 a P ha hbig hP E hlarge hmod S2 S3' (by omega) hcard

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R1
