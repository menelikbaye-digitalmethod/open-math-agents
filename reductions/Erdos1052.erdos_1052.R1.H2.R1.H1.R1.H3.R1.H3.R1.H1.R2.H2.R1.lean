import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H2.R1
-- Splits step H2 (3 simple, q = 2 mod 3 simple, a = 4 mod 8, 17 in S):
-- proves Even (v_17(n)), odd-multiple forcing (3 | a -> 241 | n ∧ (241 ∈ S ∨ 11 ∈ S),
-- 11 | a -> 353 = q ∨ 353 ∈ S), and splits e = n.factorization 17 into 4 sharp 2-adic branches
-- (e % 4 = 2, e % 8 = 4, e % 16 = 8, 16 | e) with parity-forced kernel primes (5, 29, 257).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2
  (dvd_one_add_pow_zmod dvd_sq_of_dvd_two_mul mod_double_zero)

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
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      (11 ∣ padicValNat 2 n → (353 = q ∨ 353 ∈ S) ∧ (n.primeFactors.card % 2 = 1 → 353 ∈ S)) ∧
      (5 = q ∨ 5 ∈ S) ∧ (29 = q ∨ 29 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 → 5 ∈ S) ∧ (n.primeFactors.card % 2 = 1 → 29 ∈ S)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S → Even (n.factorization 17) →
    (3 ∣ padicValNat 2 n → 241 ∣ n ∧ (241 ∈ S ∨ 11 ∈ S)) →
    n.factorization 17 % 4 = 2 → (5 ∈ S ∨ 29 ∈ S) →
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
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      (11 ∣ padicValNat 2 n → (353 = q ∨ 353 ∈ S) ∧ (n.primeFactors.card % 2 = 1 → 353 ∈ S))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S → Even (n.factorization 17) →
    (3 ∣ padicValNat 2 n → 241 ∣ n ∧ (241 ∈ S ∨ 11 ∈ S)) →
    n.factorization 17 % 8 = 4 → 41761 ∣ n →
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
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      (11 ∣ padicValNat 2 n → (353 = q ∨ 353 ∈ S) ∧ (n.primeFactors.card % 2 = 1 → 353 ∈ S))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S → Even (n.factorization 17) →
    (3 ∣ padicValNat 2 n → 241 ∣ n ∧ (241 ∈ S ∨ 11 ∈ S)) →
    n.factorization 17 % 16 = 8 → 18913 ∣ n → 184417 ∣ n →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      (11 ∣ padicValNat 2 n → (353 = q ∨ 353 ∈ S) ∧ (n.primeFactors.card % 2 = 1 → 353 ∈ S)) ∧
      (n.factorization 17 % 32 = 16 → 257 = q ∨ 257 ∈ S) ∧
      (n.factorization 17 % 32 = 16 → n.primeFactors.card % 2 = 0 → 257 ∈ S)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S → Even (n.factorization 17) →
    (3 ∣ padicValNat 2 n → 241 ∣ n ∧ (241 ∈ S ∨ 11 ∈ S)) →
    16 ∣ n.factorization 17 →
    padicValNat 2 n ≤ A

theorem zmod_sq {p : ℕ} {a b c : ZMod p} {k k2 : ℕ} (hk : 2 * k = k2) (h1 : a ^ k = b) (h2 : b * b = c) :
    a ^ k2 = c := by
  rw [← hk, mul_comm, pow_mul, h1, sq, h2]

theorem dvd_257_seventeen_16 : 257 ∣ 1 + 17 ^ 16 := by
  have h1 : (17 : ZMod 257) ^ 1 = 17 := by reduce_mod_char
  have h2 : (17 : ZMod 257) ^ 2 = 32 := zmod_sq rfl h1 (by reduce_mod_char)
  have h4 : (17 : ZMod 257) ^ 4 = 253 := zmod_sq rfl h2 (by reduce_mod_char)
  have h8 : (17 : ZMod 257) ^ 8 = 16 := zmod_sq rfl h4 (by reduce_mod_char)
  have h16 : (17 : ZMod 257) ^ 16 = 256 := zmod_sq rfl h8 (by reduce_mod_char)
  exact dvd_one_add_pow_zmod (by change 1 + (17 : ZMod 257) ^ 16 = 0; rw [h16]; reduce_mod_char)

theorem dvd_353_two_44 : 353 ∣ 1 + 2 ^ 44 := by
  exact dvd_one_add_pow_zmod (by reduce_mod_char)

theorem dvd_odd_mul_4 {p q a : ℕ} (ha : a % 8 = 4) (hqodd : q % 2 = 1) (hqa : q ∣ a)
    (hp : p ∣ 1 + 2 ^ (4 * q)) : p ∣ 1 + 2 ^ a := by
  have h4 : 4 ∣ a := by omega
  have hcop : Nat.Coprime 4 q := by
    have h2q : Nat.Coprime 2 q := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hqodd)
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2q.pow_left 2
  obtain ⟨m, hm⟩ := hcop.mul_dvd_of_dvd_of_dvd h4 hqa
  have hmodd : m % 2 = 1 := by
    by_contra he
    have hm2 : 2 ∣ m := by omega
    obtain ⟨t, rfl⟩ := hm2
    have : 8 ∣ a := ⟨q * t, by rw [hm]; ring⟩
    omega
  have hmod : a % (2 * (4 * q)) = 4 * q := by
    obtain ⟨k, hk⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    have ha' : a = 2 * (4 * q) * k + 4 * q := by rw [hm, hk]; ring
    rw [ha', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  exact hp.trans (one_add_pow_dvd_of_odd_mul hmod)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  refine ⟨max (max A1 A2) (max A3 A4),
    fun n hn S hS hcard hna h3 h2a hq_ex hsrc hqr2 hqr72 ha8 h17 => ?_⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2n : 2 ∣ n := two_dvd_of_isUnitaryPerfect hn
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h17n : 17 ∣ n := (dvd_pow_self 17 (by decide : 2 ≠ 0)).trans ((hS 17).mp h17).2.2
  have h17pf : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h17n, hn0⟩
  obtain ⟨q, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, h17', h65537, hpar, hqnot⟩ := hq_ex
  have he17_even : Even (n.factorization 17) := by
    rw [Nat.even_iff]
    by_contra hodd
    have h17eq : 17 = q := hquniq 17 h17pf (by norm_num) (by omega)
    have h17ge : 2 ≤ n.factorization 17 :=
      ((by norm_num : Nat.Prime 17).pow_dvd_iff_le_factorization hn0).mp ((hS 17).mp h17).2.2
    rw [h17eq, hqe1] at h17ge
    omega
  have mem_eq_q_or_S : ∀ r : ℕ, r.Prime → r ≠ 2 → r % 3 = 2 → r ∣ n → r = q ∨ r ∈ S := by
    intro r hr hr2 hr3 hrn
    by_cases hrS : r ∈ S
    · exact Or.inr hrS
    · apply Or.inl
      have hrpf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩
      have hpos := hr.factorization_pos_of_dvd hn0 hrn
      have hle : ¬ 2 ≤ n.factorization r := fun hge =>
        hrS ((hS r).mpr ⟨hr, hr2, (hr.pow_dvd_iff_le_factorization hn0).mpr hge⟩)
      exact hquniq r hrpf hr3 (by omega)
  have h3a : 3 ∣ padicValNat 2 n → 241 ∣ n ∧ (241 ∈ S ∨ 11 ∈ S) := by
    intro h3d
    have h241src : 241 ∣ 1 + 2 ^ n.factorization 2 := by
      rw [h2fac]
      exact dvd_odd_mul_4 (q := 3) ha8 (by norm_num) h3d (by norm_num)
    have h241n : 241 ∣ n :=
      dvd_of_dvd_two_mul (cop2 (by norm_num) (by norm_num)) (dvd_two_mul_of_src hn h2pf h241src)
    refine ⟨h241n, ?_⟩
    by_cases h241S : 241 ∈ S
    · exact Or.inl h241S
    · apply Or.inr
      have h241pf : 241 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h241n, hn0⟩
      have h241e : n.factorization 241 = 1 := by
        have hpos := (by norm_num : Nat.Prime 241).factorization_pos_of_dvd hn0 h241n
        have hle : ¬ 2 ≤ n.factorization 241 := fun hge =>
          h241S ((hS 241).mpr ⟨by norm_num, by norm_num,
            ((by norm_num : Nat.Prime 241).pow_dvd_iff_le_factorization hn0).mpr hge⟩)
        omega
      have h11src : 11 ^ 2 ∣ 1 + 241 ^ n.factorization 241 := by rw [h241e]; norm_num
      have h11n2 : 11 ^ 2 ∣ 2 * n := dvd_two_mul_of_src hn h241pf h11src
      have h11sq : 11 ^ 2 ∣ n := dvd_sq_of_dvd_two_mul (by norm_num) (by norm_num) h11n2
      exact (hS 11).mpr ⟨by norm_num, by norm_num, h11sq⟩
  have h11a : 11 ∣ padicValNat 2 n → (353 = q ∨ 353 ∈ S) ∧ (n.primeFactors.card % 2 = 1 → 353 ∈ S) := by
    intro h11d
    have h353d : 353 ∣ 2 ^ padicValNat 2 n + 1 := by
      have h1 := dvd_odd_mul_4 (q := 11) ha8 (by norm_num) h11d dvd_353_two_44
      rwa [Nat.add_comm] at h1
    have h353or : 353 = q ∨ 353 ∈ S := hcall 353 (by norm_num) (by norm_num) h353d
    refine ⟨h353or, fun hodd => ?_⟩
    have hnot : ¬ (1 + q ^ n.factorization q) % 9 = 3 := fun heq => by
      have := hpar.mpr heq; omega
    rw [hqe1, pow_one] at hnot
    rcases h353or with rfl | h353S
    · omega
    · exact h353S
  have he17_2 : n.factorization 17 % 2 = 0 := Nat.even_iff.mp he17_even
  by_cases he4 : n.factorization 17 % 4 = 2
  · have h5n : 5 ∣ n :=
      dvd_of_dvd_two_mul (cop2 (by norm_num) (by norm_num))
        (dvd_two_mul_of_src hn h17pf ((by norm_num : 5 ∣ 1 + 17 ^ 2).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) he4)))
    have h29n : 29 ∣ n :=
      dvd_of_dvd_two_mul (cop2 (by norm_num) (by norm_num))
        (dvd_two_mul_of_src hn h17pf ((by norm_num : 29 ∣ 1 + 17 ^ 2).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) he4)))
    have h5or : 5 = q ∨ 5 ∈ S := mem_eq_q_or_S 5 (by norm_num) (by norm_num) (by norm_num) h5n
    have h29or : 29 = q ∨ 29 ∈ S := mem_eq_q_or_S 29 (by norm_num) (by norm_num) (by norm_num) h29n
    have h5or29 : 5 ∈ S ∨ 29 ∈ S := by
      rcases h5or with rfl | h5S
      · rcases h29or with h29q | h29S
        · omega
        · exact Or.inr h29S
      · exact Or.inl h5S
    have h5par : n.primeFactors.card % 2 = 0 → 5 ∈ S := fun hev => by
      have hqmod := hpar.mp hev
      rw [hqe1, pow_one] at hqmod
      rcases h5or with rfl | h5S
      · omega
      · exact h5S
    have h29par : n.primeFactors.card % 2 = 1 → 29 ∈ S := fun hodd => by
      have hnot : ¬ (1 + q ^ n.factorization q) % 9 = 3 := fun heq => by
        have := hpar.mpr heq; omega
      rw [hqe1, pow_one] at hnot
      rcases h29or with rfl | h29S
      · omega
      · exact h29S
    exact (hA1 n hn S hS hcard hna h3 h2a
      ⟨q, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, h17', h65537, hpar, hqnot, h11a,
        h5or, h29or, h5par, h29par⟩
      hsrc hqr2 hqr72 ha8 h17 he17_even h3a he4 h5or29).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · have hm4 : n.factorization 17 % 4 = 0 := mod_double_zero rfl he17_2 he4
    by_cases he8 : n.factorization 17 % 8 = 4
    · have h41761 : 41761 ∣ n :=
        dvd_of_dvd_two_mul (cop2 (by norm_num) (by norm_num))
          (dvd_two_mul_of_src hn h17pf ((by norm_num : 41761 ∣ 1 + 17 ^ 4).trans (one_add_pow_dvd_of_odd_mul (e0 := 4) he8)))
      exact (hA2 n hn S hS hcard hna h3 h2a
        ⟨q, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, h17', h65537, hpar, hqnot, h11a⟩
        hsrc hqr2 hqr72 ha8 h17 he17_even h3a he8 h41761).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    · have hm8 : n.factorization 17 % 8 = 0 := mod_double_zero rfl hm4 he8
      by_cases he16 : n.factorization 17 % 16 = 8
      · have h18913 : 18913 ∣ n :=
          dvd_of_dvd_two_mul (cop2 (by norm_num) (by norm_num))
            (dvd_two_mul_of_src hn h17pf ((by norm_num : 18913 ∣ 1 + 17 ^ 8).trans (one_add_pow_dvd_of_odd_mul (e0 := 8) he16)))
        have h184417 : 184417 ∣ n :=
          dvd_of_dvd_two_mul (cop2 (by norm_num) (by norm_num))
            (dvd_two_mul_of_src hn h17pf ((by norm_num : 184417 ∣ 1 + 17 ^ 8).trans (one_add_pow_dvd_of_odd_mul (e0 := 8) he16)))
        exact (hA3 n hn S hS hcard hna h3 h2a
          ⟨q, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, h17', h65537, hpar, hqnot, h11a⟩
          hsrc hqr2 hqr72 ha8 h17 he17_even h3a he16 h18913 h184417).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · have hm16 : n.factorization 17 % 16 = 0 := mod_double_zero rfl hm8 he16
        have hd16 : 16 ∣ n.factorization 17 := Nat.dvd_of_mod_eq_zero hm16
        have h257or : n.factorization 17 % 32 = 16 → 257 = q ∨ 257 ∈ S := fun he32 => by
          have h257n : 257 ∣ n :=
            dvd_of_dvd_two_mul (cop2 (by norm_num) (by norm_num))
              (dvd_two_mul_of_src hn h17pf (dvd_257_seventeen_16.trans (one_add_pow_dvd_of_odd_mul (e0 := 16) he32)))
          exact mem_eq_q_or_S 257 (by norm_num) (by norm_num) (by norm_num) h257n
        have h257par : n.factorization 17 % 32 = 16 → n.primeFactors.card % 2 = 0 → 257 ∈ S :=
          fun he32 hev => by
            have hqmod := hpar.mp hev
            rw [hqe1, pow_one] at hqmod
            rcases h257or he32 with rfl | h257S
            · omega
            · exact h257S
        exact (hA4 n hn S hS hcard hna h3 h2a
          ⟨q, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, h17', h65537, hpar, hqnot, h11a, h257or, h257par⟩
          hsrc hqr2 hqr72 ha8 h17 he17_even h3a hd16).trans
          ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R1
