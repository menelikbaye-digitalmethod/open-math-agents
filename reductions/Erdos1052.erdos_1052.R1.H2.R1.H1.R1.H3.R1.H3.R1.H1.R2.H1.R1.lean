import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H1.R1
-- Exact mod-25 dichotomy on a % 4 = 2 separating simple q = 5 (with parity & LTE exclusion
-- and 29/113/53 kernel forcing) from squared 5 in S with 5 | a (a % 20 = 10, forcing 41)
-- vs 5 in S with 5 not dividing a (forcing an explicit cross-prime source p != 2, 3, 5).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      q = 5) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 4 = 2 →
    n.primeFactors.card % 2 = 1 → ¬ 5 ∣ padicValNat 2 n → 5 ∉ S →
    (∀ c, c.Prime → c % 3 = 2 → c ≠ 5 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) →
    (padicValNat 2 n % 28 = 14 → 29 ∈ S ∧ 113 ∈ S) →
    (padicValNat 2 n % 52 = 26 → 53 ∈ S) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      q ≠ 5 ∧ (41 = q ∨ 41 ∈ S) ∧ (n.primeFactors.card % 2 = 0 → 41 ∈ S)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 20 = 10 → 5 ∈ S → 25 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      q ≠ 5) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 4 = 2 → ¬ 5 ∣ padicValNat 2 n → 5 ∈ S →
    ¬ 25 ∣ 2 ^ padicValNat 2 n + 1 →
    (∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ 5 ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

theorem pow2_zmod25_mod (a : ℕ) :
    ((2 : ZMod 25) ^ a) = (2 : ZMod 25) ^ (a % 20) := by
  have h20 : (2 : ZMod 25) ^ 20 = 1 := by decide
  conv_lhs => rw [← Nat.div_add_mod a 20, pow_add, pow_mul, h20, one_pow, one_mul]

theorem dvd25_iff_mod20 {a : ℕ} (ha4 : a % 4 = 2) :
    25 ∣ 2 ^ a + 1 ↔ a % 20 = 10 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [pow2_zmod25_mod a]
  have hcases : a % 20 = 2 ∨ a % 20 = 6 ∨ a % 20 = 10 ∨ a % 20 = 14 ∨ a % 20 = 18 := by omega
  rcases hcases with h | h | h | h | h <;> rw [h] <;> decide

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), fun n hn S hS hcard hna h3 h2a hq_ex hsrc hqr2 hqr72 ha4 => ?_⟩
  obtain ⟨q, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, _, _, hpar, hqa, h5or, h5par⟩ := hq_ex
  have hn0 : n ≠ 0 := hn.2.ne'
  have h5dvd : 5 ∣ 2 ^ padicValNat 2 n + 1 := by
    have h1 := (by norm_num : 5 ∣ 1 + 2 ^ 2).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) ha4)
    rwa [Nat.add_comm] at h1
  rcases h5or with rfl | h5S
  · have hpar_odd : n.primeFactors.card % 2 = 1 := by
      by_contra hev
      have hev0 : n.primeFactors.card % 2 = 0 := by omega
      have hmod := hpar.mp hev0
      rw [hqe1, pow_one] at hmod
      omega
    have hnot5a : ¬ 5 ∣ padicValNat 2 n := hqa h5dvd
    have h5notS : 5 ∉ S := fun hmem => by
      have hsq : 5 ^ 2 ∣ n := ((hS 5).mp hmem).2.2
      have hle : 2 ≤ n.factorization 5 := ((by norm_num : Nat.Prime 5).pow_dvd_iff_le_factorization hn0).mp hsq
      omega
    have hcall5 : ∀ c, c.Prime → c % 3 = 2 → c ≠ 5 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S := by
      intro c hcp hc3 hc5 hcd
      rcases hcall c hcp hc3 hcd with rfl | hcS
      · exact absurd rfl hc5
      · exact hcS
    have h28 : padicValNat 2 n % 28 = 14 → 29 ∈ S ∧ 113 ∈ S := fun ha28 => by
      have h29 : 29 ∣ 2 ^ padicValNat 2 n + 1 := by
        have h1 := (by norm_num : 29 ∣ 1 + 2 ^ 14).trans (one_add_pow_dvd_of_odd_mul (e0 := 14) ha28)
        rwa [Nat.add_comm] at h1
      have h113 : 113 ∣ 2 ^ padicValNat 2 n + 1 := by
        have h1 := (by norm_num : 113 ∣ 1 + 2 ^ 14).trans (one_add_pow_dvd_of_odd_mul (e0 := 14) ha28)
        rwa [Nat.add_comm] at h1
      exact ⟨hcall5 29 (by norm_num) (by norm_num) (by norm_num) h29,
        hcall5 113 (by norm_num) (by norm_num) (by norm_num) h113⟩
    have h52 : padicValNat 2 n % 52 = 26 → 53 ∈ S := fun ha52 => by
      have h53 : 53 ∣ 2 ^ padicValNat 2 n + 1 := by
        have h1 := (by norm_num : 53 ∣ 1 + 2 ^ 26).trans (one_add_pow_dvd_of_odd_mul (e0 := 26) ha52)
        rwa [Nat.add_comm] at h1
      exact hcall5 53 (by norm_num) (by norm_num) (by norm_num) h53
    exact (hA1 n hn S hS hcard hna h3 h2a ⟨5, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, hpar, hqa, rfl⟩
      hsrc hqr2 hqr72 ha4 hpar_odd hnot5a h5notS hcall5 h28 h52).trans (le_max_left _ _)
  · have hq5 : q ≠ 5 := by
      rintro rfl
      have hsq : 5 ^ 2 ∣ n := ((hS 5).mp h5S).2.2
      have hle : 2 ≤ n.factorization 5 := ((by norm_num : Nat.Prime 5).pow_dvd_iff_le_factorization hn0).mp hsq
      omega
    by_cases h5a : 5 ∣ padicValNat 2 n
    · have ha20 : padicValNat 2 n % 20 = 10 := by omega
      have h25 : 25 ∣ 2 ^ padicValNat 2 n + 1 := (dvd25_iff_mod20 ha4).mpr ha20
      have h41d : 41 ∣ 2 ^ padicValNat 2 n + 1 := by
        have h1 := (by norm_num : 41 ∣ 1 + 2 ^ 10).trans (one_add_pow_dvd_of_odd_mul (e0 := 10) ha20)
        rwa [Nat.add_comm] at h1
      have h41or : 41 = q ∨ 41 ∈ S := hcall 41 (by norm_num) (by norm_num) h41d
      have h41par : n.primeFactors.card % 2 = 0 → 41 ∈ S := fun hev => by
        have hmod := hpar.mp hev
        rw [hqe1, pow_one] at hmod
        rcases h41or with rfl | h41S
        · omega
        · exact h41S
      exact (hA2 n hn S hS hcard hna h3 h2a ⟨q, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, hpar, hqa, hq5, h41or, h41par⟩
        hsrc hqr2 hqr72 ha20 h5S h25).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hnot25 : ¬ 25 ∣ 2 ^ padicValNat 2 n + 1 := by
        intro h25
        have ha20 := (dvd25_iff_mod20 ha4).mp h25
        exact h5a ⟨padicValNat 2 n / 20 * 2 + 1, by omega⟩
      have hsrc5 : ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ 5 ∣ 1 + p ^ n.factorization p := by
        rcases hsrc 5 h5S with h25 | ⟨p, hppf, hp2, hp5, h5p⟩
        · exact absurd (by rwa [show (5 : ℕ) ^ 2 = 25 by norm_num] at h25) hnot25
        · refine ⟨p, hppf, hp2, ?_, hp5, h5p⟩
          rintro rfl
          rw [h3, pow_one] at h5p
          omega
      exact (hA3 n hn S hS hcard hna h3 h2a ⟨q, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, hpar, hqa, hq5⟩
        hsrc hqr2 hqr72 ha4 h5a h5S hnot25 hsrc5).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H1_R1
