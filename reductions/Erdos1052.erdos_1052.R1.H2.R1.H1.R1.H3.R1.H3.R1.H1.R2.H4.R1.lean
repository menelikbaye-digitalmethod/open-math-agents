import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H4.R1
-- Exact 2-adic Fermat tower split of 16 | a:
--   H1 (a % 32 = 16): 65537 in S, q != 65537, and full mod-65537^2 LTE vs cross-prime source;
--   H2 (a % 64 = 32): 641 forcing + unconditional 6700417 | n;
--   H3 (64 | a): 64 | a + (a % 128 = 64 -> 274177 | n).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_of_dvd_two_mul dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2 (sq_dvd_seed_of_dvd_exp mod_double_zero)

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
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧ q ≠ 65537) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    ((65537 ∣ padicValNat 2 n ∧ 65537 ^ 2 ∣ 2 ^ padicValNat 2 n + 1) ∨
      (¬ 65537 ∣ padicValNat 2 n ∧ ¬ 65537 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∧
        ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 65537 ∧ 65537 ∣ 1 + p ^ n.factorization p)) →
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
      (641 = q ∨ 641 ∈ S) ∧ (n.primeFactors.card % 2 = 1 → 641 ∈ S)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 64 = 32 → 6700417 ∣ n →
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
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    64 ∣ padicValNat 2 n → (padicValNat 2 n % 128 = 64 → 274177 ∣ n) →
    padicValNat 2 n ≤ A

theorem int_sub_one_pow_mod (q : ℤ) (k : ℕ) :
    q ^ 2 ∣ (q - 1) ^ k - (-1 : ℤ) ^ k * (1 - (k : ℤ) * q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨t, ht⟩
    refine ⟨t * (q - 1) - (-1 : ℤ) ^ k * (k : ℤ), ?_⟩
    have h1 : (q - 1) ^ k = (-1 : ℤ) ^ k * (1 - (k : ℤ) * q) + q ^ 2 * t := by linarith
    rw [pow_succ, h1, pow_succ]
    push_cast
    ring

theorem dvd_exp_of_sq_dvd_65537 {a : ℕ} (ha32 : a % 32 = 16) (hdvd : 65537 ^ 2 ∣ 2 ^ a + 1) :
    65537 ∣ a := by
  set k := a / 16
  have ha_eq : a = 16 * k := by omega
  have hk_odd : Odd k := ⟨a / 32, by omega⟩
  have h2_16 : ((2 : ℤ) ^ 16) = (65537 : ℤ) - 1 := by norm_num
  have hdvdZ : ((65537 : ℤ) ^ 2) ∣ (2 : ℤ) ^ a + 1 := by exact_mod_cast hdvd
  have hpowZ : (2 : ℤ) ^ a = ((65537 : ℤ) - 1) ^ k := by rw [ha_eq, pow_mul, h2_16]
  rw [hpowZ] at hdvdZ
  have hmod := int_sub_one_pow_mod 65537 k
  rw [hk_odd.neg_one_pow] at hmod
  have hdiff : ((65537 : ℤ) ^ 2) ∣ (k : ℤ) * 65537 := by
    have hsub := dvd_sub hdvdZ hmod
    have heq : (((65537 : ℤ) - 1) ^ k + 1) - (((65537 : ℤ) - 1) ^ k - (-1 : ℤ) * (1 - (k : ℤ) * 65537)) =
        (k : ℤ) * 65537 := by ring
    rw [heq] at hsub
    exact hsub
  rcases hdiff with ⟨t, ht⟩
  have hkdvdZ : (65537 : ℤ) ∣ (k : ℤ) := ⟨t, by nlinarith⟩
  have hkdvd : 65537 ∣ k := Int.natCast_dvd_natCast.mp hkdvdZ
  exact hkdvd.trans ⟨16, by omega⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2.H4 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), fun n hn S hS hcard hna h3 h2a hq_ex hsrc hqr2 hqr72 hd16 => ?_⟩
  obtain ⟨q, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, _, h65537, hpar, hqa, h641or, h641par⟩ := hq_ex
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2n : 2 ∣ n := two_dvd_of_isUnitaryPerfect hn
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm16 : padicValNat 2 n % 16 = 0 := Nat.mod_eq_zero_of_dvd hd16
  by_cases ha32 : padicValNat 2 n % 32 = 16
  · have h65S : 65537 ∈ S := h65537 ha32
    have h65p : Nat.Prime 65537 := ((hS 65537).mp h65S).1
    have hq65 : q ≠ 65537 := by
      rintro rfl
      have hsq : 65537 ^ 2 ∣ n := ((hS 65537).mp h65S).2.2
      have hle : 2 ≤ n.factorization 65537 :=
        (h65p.pow_dvd_iff_le_factorization hn0).mp hsq
      linarith
    have h65dvd : 65537 ∣ 2 ^ padicValNat 2 n + 1 := by
      have h65_16 : 65537 ∣ 1 + 2 ^ 16 := ⟨1, by norm_num⟩
      have h1 := h65_16.trans (one_add_pow_dvd_of_odd_mul (e0 := 16) ha32)
      rwa [Nat.add_comm] at h1
    have hbranch : (65537 ∣ padicValNat 2 n ∧ 65537 ^ 2 ∣ 2 ^ padicValNat 2 n + 1) ∨
        (¬ 65537 ∣ padicValNat 2 n ∧ ¬ 65537 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∧
          ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 65537 ∧ 65537 ∣ 1 + p ^ n.factorization p) := by
      by_cases h65a : 65537 ∣ padicValNat 2 n
      · refine Or.inl ⟨h65a, ?_⟩
        have h1 := sq_dvd_seed_of_dvd_exp h65p (by norm_num) h65dvd h65a
        rwa [Nat.add_comm] at h1
      · have hnot_sq : ¬ 65537 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 := fun hsq =>
          h65a (dvd_exp_of_sq_dvd_65537 ha32 hsq)
        rcases hsrc 65537 h65S with hsq | ⟨p, hppf, hp2, hp65, h65p⟩
        · exact absurd hsq hnot_sq
        · refine Or.inr ⟨h65a, hnot_sq, p, hppf, hp2, ?_, hp65, h65p⟩
          rintro rfl
          rw [h3, pow_one] at h65p
          omega
    exact (hA1 n hn S hS hcard hna h3 h2a ⟨q, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, hpar, hqa, hq65⟩
      hsrc hqr2 hqr72 ha32 h65S hbranch).trans (le_max_left _ _)
  · have hm32 : padicValNat 2 n % 32 = 0 := mod_double_zero rfl hm16 ha32
    by_cases ha64 : padicValNat 2 n % 64 = 32
    · have ha64' : n.factorization 2 % 64 = 32 := by rwa [h2fac]
      have h670_32 : 6700417 ∣ 1 + 2 ^ 32 := ⟨641, by norm_num⟩
      have h670d : 6700417 ∣ 1 + 2 ^ n.factorization 2 :=
        h670_32.trans (one_add_pow_dvd_of_odd_mul (e0 := 32) ha64')
      have h670cop : Nat.Coprime 6700417 2 := Nat.coprime_two_right.mpr ⟨3350208, by norm_num⟩
      have h670n : 6700417 ∣ n := dvd_of_dvd_two_mul h670cop (dvd_two_mul_of_src hn h2pf h670d)
      exact (hA2 n hn S hS hcard hna h3 h2a
        ⟨q, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, hpar, hqa, h641or ha64, h641par ha64⟩
        hsrc hqr2 hqr72 ha64 h670n).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hm64 : padicValNat 2 n % 64 = 0 := mod_double_zero rfl hm32 ha64
      have hd64 : 64 ∣ padicValNat 2 n := Nat.dvd_of_mod_eq_zero hm64
      have h274 : padicValNat 2 n % 128 = 64 → 274177 ∣ n := fun ha128 => by
        have ha128' : n.factorization 2 % 128 = 64 := by rwa [h2fac]
        have h274_64 : 274177 ∣ 1 + 2 ^ 64 := ⟨67280421310721, by norm_num⟩
        have h274d : 274177 ∣ 1 + 2 ^ n.factorization 2 :=
          h274_64.trans (one_add_pow_dvd_of_odd_mul (e0 := 64) ha128')
        have h274cop : Nat.Coprime 274177 2 := Nat.coprime_two_right.mpr ⟨137088, by norm_num⟩
        exact dvd_of_dvd_two_mul h274cop (dvd_two_mul_of_src hn h2pf h274d)
      exact (hA3 n hn S hS hcard hna h3 h2a
        ⟨q, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, hpar, hqa⟩
        hsrc hqr2 hqr72 hd64 h274).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1
