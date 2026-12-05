import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R2
-- Complementary split of step H2 (a = 64 mod 128, 274177^2 | n or 137089^2 | n):
-- proves 67280421310721^2 | n, Even (v_{67280421310721}(n)), 3 <= |S|, ¬ 3 | a,
-- and conditional kernel forcing for 5, 7, 13, 17 | a, splitting on 274177^2 | n vs simple 274177.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.Erdos1052C17

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    274177 ^ 2 ∣ n →
    67280421310721 ^ 2 ∣ n → Even (n.factorization 67280421310721) → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n →
    (5 ∣ padicValNat 2 n → 286721 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    (7 ∣ padicValNat 2 n → 1489153 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    (13 ∣ padicValNat 2 n → 3329 ^ 2 ∣ n) →
    (17 ∣ padicValNat 2 n → 544001 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    137089 ^ 2 ∣ n → ¬ 274177 ^ 2 ∣ n → 274177 ∣ n →
    67280421310721 ^ 2 ∣ n → Even (n.factorization 67280421310721) → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n →
    (5 ∣ padicValNat 2 n → 286721 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    (7 ∣ padicValNat 2 n → 1489153 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    (13 ∣ padicValNat 2 n → 3329 ^ 2 ∣ n) →
    (17 ∣ padicValNat 2 n → 544001 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    padicValNat 2 n ≤ A

theorem zmod_ne_one {p v : ℕ} (hv1 : 1 < v) (hvp : v < p) : (v : ZMod p) ≠ 1 := by
  intro h
  have h1 : ((v : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rw [Nat.mod_eq_of_lt hvp, Nat.mod_eq_of_lt (by omega)] at h1
  omega

theorem prime_dvd_pow_eq {q r k : ℕ} (hq : q.Prime) (hr : r.Prime) (h : q ∣ r ^ k) : q = r :=
  (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow h)

theorem dvd_pow_add_one_zmod {p d : ℕ} (h : (2 : ZMod p) ^ d + 1 = 0) : p ∣ 2 ^ d + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h

theorem dvd_odd_mul_64 {p q a : ℕ} (ha : a % 128 = 64) (hqodd : q % 2 = 1) (hqa : q ∣ a)
    (hp : p ∣ 2 ^ (64 * q) + 1) : p ∣ 2 ^ a + 1 := by
  have h64 : 64 ∣ a := by omega
  have hcop : Nat.Coprime 64 q := by
    have h2q : Nat.Coprime 2 q := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hqodd)
    simpa [show (64 : ℕ) = 2 ^ 6 by norm_num] using h2q.pow_left 6
  obtain ⟨m, hm⟩ := hcop.mul_dvd_of_dvd_of_dvd h64 hqa
  have hmodd : Odd m := by
    rw [Nat.odd_iff]
    by_contra he
    have hm2 : 2 ∣ m := by omega
    obtain ⟨t, rfl⟩ := hm2
    have : 128 ∣ a := ⟨q * t, by rw [hm]; ring⟩
    omega
  rw [hm]
  exact hp.trans (odd_mult hmodd)

theorem prime_166571 : Nat.Prime 166571 := by
  apply lucas_primality 166571 (2 : ZMod 166571)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 166571 - 1 = 2 * 5 * 16657 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        have hq_eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqd
        subst hq_eq
        have hv : (2 : ZMod 166571) ^ ((166571 - 1) / 2) = (166570 : ZMod 166571) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
        subst hq_eq
        have hv : (2 : ZMod 166571) ^ ((166571 - 1) / 5) = (36866 : ZMod 166571) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 16657 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
      subst hq_eq
      have hv : (2 : ZMod 166571) ^ ((166571 - 1) / 16657) = (1024 : ZMod 166571) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_2998279 : Nat.Prime 2998279 := by
  apply lucas_primality 2998279 (3 : ZMod 2998279)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 2998279 - 1 = 2 * 3 ^ 2 * 166571 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        have hq_eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqd
        subst hq_eq
        have hv : (3 : ZMod 2998279) ^ ((2998279 - 1) / 2) = (2998278 : ZMod 2998279) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 3 := prime_dvd_pow_eq hq (by norm_num) hright
        subst hq_eq
        have hv : (3 : ZMod 2998279) ^ ((2998279 - 1) / 3) = (2714024 : ZMod 2998279) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 166571 := (Nat.prime_dvd_prime_iff_eq hq prime_166571).mp hright
      subst hq_eq
      have hv : (3 : ZMod 2998279) ^ ((2998279 - 1) / 166571) = (642498 : ZMod 2998279) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  apply lucas_primality 67280421310721 (3 : ZMod 67280421310721)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 67280421310721 - 1 = 2 ^ 8 * 5 * 47 * 373 * 2998279 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        rcases hq.dvd_mul.mp hqd with hqd | hright
        ·
          rcases hq.dvd_mul.mp hqd with hqd | hright
          ·
            have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
            subst hq_eq
            have hv : (3 : ZMod 67280421310721) ^ ((67280421310721 - 1) / 2) = (67280421310720 : ZMod 67280421310721) := by reduce_mod_char
            rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
          · have hq_eq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
            subst hq_eq
            have hv : (3 : ZMod 67280421310721) ^ ((67280421310721 - 1) / 5) = (8348471219631 : ZMod 67280421310721) := by reduce_mod_char
            rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
        · have hq_eq : q = 47 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
          subst hq_eq
          have hv : (3 : ZMod 67280421310721) ^ ((67280421310721 - 1) / 47) = (29801263682154 : ZMod 67280421310721) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 373 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
        subst hq_eq
        have hv : (3 : ZMod 67280421310721) ^ ((67280421310721 - 1) / 373) = (65541179653181 : ZMod 67280421310721) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 2998279 := (Nat.prime_dvd_prime_iff_eq hq prime_2998279).mp hright
      subst hq_eq
      have hv : (3 : ZMod 67280421310721) ^ ((67280421310721 - 1) / 2998279) = (61150258807256 : ZMod 67280421310721) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_274177 : Nat.Prime 274177 := by
  apply lucas_primality 274177 (5 : ZMod 274177)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 274177 - 1 = 2 ^ 8 * 3 ^ 2 * 7 * 17 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        rcases hq.dvd_mul.mp hqd with hqd | hright
        ·
          have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
          subst hq_eq
          have hv : (5 : ZMod 274177) ^ ((274177 - 1) / 2) = (274176 : ZMod 274177) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
        · have hq_eq : q = 3 := prime_dvd_pow_eq hq (by norm_num) hright
          subst hq_eq
          have hv : (5 : ZMod 274177) ^ ((274177 - 1) / 3) = (135453 : ZMod 274177) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
        subst hq_eq
        have hv : (5 : ZMod 274177) ^ ((274177 - 1) / 7) = (2009 : ZMod 274177) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
      subst hq_eq
      have hv : (5 : ZMod 274177) ^ ((274177 - 1) / 17) = (216812 : ZMod 274177) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_286721 : Nat.Prime 286721 := by
  apply lucas_primality 286721 (11 : ZMod 286721)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 286721 - 1 = 2 ^ 13 * 5 * 7 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
        subst hq_eq
        have hv : (11 : ZMod 286721) ^ ((286721 - 1) / 2) = (286720 : ZMod 286721) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
        subst hq_eq
        have hv : (11 : ZMod 286721) ^ ((286721 - 1) / 5) = (103864 : ZMod 286721) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
      subst hq_eq
      have hv : (11 : ZMod 286721) ^ ((286721 - 1) / 7) = (196126 : ZMod 286721) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_1489153 : Nat.Prime 1489153 := by
  apply lucas_primality 1489153 (5 : ZMod 1489153)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 1489153 - 1 = 2 ^ 8 * 3 * 7 * 277 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        rcases hq.dvd_mul.mp hqd with hqd | hright
        ·
          have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
          subst hq_eq
          have hv : (5 : ZMod 1489153) ^ ((1489153 - 1) / 2) = (1489152 : ZMod 1489153) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
        · have hq_eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
          subst hq_eq
          have hv : (5 : ZMod 1489153) ^ ((1489153 - 1) / 3) = (1462725 : ZMod 1489153) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
        subst hq_eq
        have hv : (5 : ZMod 1489153) ^ ((1489153 - 1) / 7) = (399345 : ZMod 1489153) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 277 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
      subst hq_eq
      have hv : (5 : ZMod 1489153) ^ ((1489153 - 1) / 277) = (605762 : ZMod 1489153) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_544001 : Nat.Prime 544001 := by
  apply lucas_primality 544001 (3 : ZMod 544001)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 544001 - 1 = 2 ^ 8 * 5 ^ 3 * 17 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
        subst hq_eq
        have hv : (3 : ZMod 544001) ^ ((544001 - 1) / 2) = (544000 : ZMod 544001) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 5 := prime_dvd_pow_eq hq (by norm_num) hright
        subst hq_eq
        have hv : (3 : ZMod 544001) ^ ((544001 - 1) / 5) = (386047 : ZMod 544001) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
      subst hq_eq
      have hv : (3 : ZMod 544001) ^ ((544001 - 1) / 17) = (130769 : ZMod 544001) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem card_ge_three_of_two {S : Finset ℕ} {p1 p2 : ℕ} (h1 : p1 ∈ S) (h2 : p2 ∈ S) (hne : p1 ≠ p2)
    (hthick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hle : (1 + 5 / (p1 : ℚ)) * (1 + 5 / (p2 : ℚ)) ≤ 2501 / 2500) : 3 ≤ S.card := by
  have hsub : ({p1, p2} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard : 2 ≤ S.card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this
  by_contra hc
  have hS : S = {p1, p2} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; omega)).symm
  rw [hS, Finset.prod_pair hne] at hthick
  linarith

theorem card_ge_four_of_three {S : Finset ℕ} {p1 p2 p3 : ℕ}
    (h1 : p1 ∈ S) (h2 : p2 ∈ S) (h3 : p3 ∈ S)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hthick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hle : (1 + 5 / (p1 : ℚ)) * ((1 + 5 / (p2 : ℚ)) * (1 + 5 / (p3 : ℚ))) ≤ 2501 / 2500) :
    4 ≤ S.card := by
  have hsub : ({p1, p2, p3} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hc3 : ({p1, p2, p3} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hcard : 3 ≤ S.card := by
    have := Finset.card_le_card hsub
    omega
  by_contra hc
  have hS : S = {p1, p2, p3} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  rw [hS, Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23] at hthick
  linarith

theorem f6_structure {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hres : ∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z))
    (hl : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h48 : 48 ≤ padicValNat 2 n)
    (hthick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (h64 : padicValNat 2 n % 128 = 64)
    (hpair : 274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) :
    67280421310721 ^ 2 ∣ n ∧ Even (n.factorization 67280421310721) ∧ 3 ≤ S.card ∧
    ¬ 3 ∣ padicValNat 2 n ∧
    (5 ∣ padicValNat 2 n → 286721 ^ 2 ∣ n ∧ 4 ≤ S.card) ∧
    (7 ∣ padicValNat 2 n → 1489153 ^ 2 ∣ n ∧ 4 ≤ S.card) ∧
    (13 ∣ padicValNat 2 n → 3329 ^ 2 ∣ n) ∧
    (17 ∣ padicValNat 2 n → 544001 ^ 2 ∣ n ∧ 4 ≤ S.card) ∧
    (¬ 274177 ^ 2 ∣ n → 274177 ∣ n) := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have toSq : ∀ q, q ∈ S → q ^ 2 ∣ n := fun q hq => ((hS q).mp hq).2.2
  have not_dvd : ∀ q : ℕ, q.Prime → q < 1899 →
      q ≠ 2 → q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → q ≠ 991 → q ≠ 1783 → ¬ q ∣ n := by
    intro q hq hqlt h2' h3' h5' h7' h19' h31' h223' h991' h1783' hqd
    rcases hl q hq hqd hqlt with e | e | e | e | e | e | e | e | e
    · exact h2' e
    · exact h3' e
    · exact h5' e
    · exact h7' e
    · exact h19' e
    · exact h31' e
    · exact h223' e
    · exact h991' e
    · exact h1783' e
  have force_of_bad : ∀ (p q : ℕ), p.Prime → p ≠ 2 → p ∣ 2 ^ padicValNat 2 n + 1 →
      q.Prime → q ≠ 2 → q < 1899 → ¬ q ∣ n → q ∣ p + 1 → p ∈ S := by
    intro p q hp hp2 hpd hq hq2 hqlt hqnd hqp
    by_contra hpS
    have hpP := S5 p hp hp2 hpS hpd
    have hqP := S1 q hq hq2 (big_notMem hNb (lt_trans hqlt (by norm_num))) p hpP hqp
    exact hqnd ((hmem q).mp hqP).2.2.1
  have hF6_dvd : 67280421310721 ∣ 2 ^ padicValNat 2 n + 1 :=
    dvd_odd_mul_64 (q := 1) h64 (by norm_num) (one_dvd _)
      (dvd_pow_add_one_zmod (by reduce_mod_char))
  have hF6_S : 67280421310721 ∈ S :=
    force_of_bad 67280421310721 109 prime_67280421310721 (by norm_num) hF6_dvd
      (by norm_num) (by norm_num) (by norm_num)
      (not_dvd 109 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
  have hF6_even : Even (n.factorization 67280421310721) :=
    (hres S subset_rfl hNS hadm2).2 67280421310721 hF6_S (by norm_num)
  have hcard3 : 3 ≤ S.card := by
    rcases hpair with h274 | h137
    · have h274S : 274177 ∈ S := (hS 274177).mpr ⟨prime_274177, by norm_num, h274⟩
      exact card_ge_three_of_two h274S hF6_S (by norm_num) hthick (by norm_num)
    · have h137S : 137089 ∈ S := (hS 137089).mpr ⟨by norm_num, by norm_num, h137⟩
      exact card_ge_three_of_two h137S hF6_S (by norm_num) hthick (by norm_num)
  have card4_of : ∀ (r : ℕ), r ∈ S → r ≠ 274177 → r ≠ 137089 → r ≠ 67280421310721 →
      (1 + 5 / (274177 : ℚ)) * ((1 + 5 / (67280421310721 : ℚ)) * (1 + 5 / (r : ℚ))) ≤ 2501 / 2500 →
      (1 + 5 / (137089 : ℚ)) * ((1 + 5 / (67280421310721 : ℚ)) * (1 + 5 / (r : ℚ))) ≤ 2501 / 2500 →
      4 ≤ S.card := by
    intro r hrS hr274 hr137 hrF6 hle1 hle2
    rcases hpair with h274 | h137
    · have h274S : 274177 ∈ S := (hS 274177).mpr ⟨prime_274177, by norm_num, h274⟩
      exact card_ge_four_of_three h274S hF6_S hrS (by norm_num) hr274.symm hrF6.symm hthick hle1
    · have h137S : 137089 ∈ S := (hS 137089).mpr ⟨by norm_num, by norm_num, h137⟩
      exact card_ge_four_of_three h137S hF6_S hrS (by norm_num) hr137.symm hrF6.symm hthick hle2
  have hnot3 : ¬ 3 ∣ padicValNat 2 n := by
    intro h3a
    have h769d : 769 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_odd_mul_64 (q := 3) h64 (by norm_num) h3a (dvd_pow_add_one_zmod (by reduce_mod_char))
    have h769P := S5 769 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) h769d
    exact not_dvd 769 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((hmem 769).mp h769P).2.2.1
  refine ⟨toSq _ hF6_S, hF6_even, hcard3, hnot3, ?_, ?_, ?_, ?_, ?_⟩
  · intro h5a
    have hd : 286721 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_odd_mul_64 (q := 5) h64 (by norm_num) h5a (dvd_pow_add_one_zmod (by reduce_mod_char))
    have hS' : 286721 ∈ S :=
      force_of_bad 286721 17 prime_286721 (by norm_num) hd
        (by norm_num) (by norm_num) (by norm_num)
        (not_dvd 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by norm_num)
    exact ⟨toSq _ hS', card4_of 286721 hS' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · intro h7a
    have hd : 1489153 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_odd_mul_64 (q := 7) h64 (by norm_num) h7a (dvd_pow_add_one_zmod (by reduce_mod_char))
    have hS' : 1489153 ∈ S :=
      force_of_bad 1489153 71 prime_1489153 (by norm_num) hd
        (by norm_num) (by norm_num) (by norm_num)
        (not_dvd 71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by norm_num)
    exact ⟨toSq _ hS', card4_of 1489153 hS' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · intro h13a
    have hd : 3329 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_odd_mul_64 (q := 13) h64 (by norm_num) h13a (dvd_pow_add_one_zmod (by reduce_mod_char))
    exact toSq _ (force_of_bad 3329 37 (by norm_num) (by norm_num) hd
      (by norm_num) (by norm_num) (by norm_num)
      (not_dvd 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num))
  · intro h17a
    have hd : 544001 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_odd_mul_64 (q := 17) h64 (by norm_num) h17a (dvd_pow_add_one_zmod (by reduce_mod_char))
    have hS' : 544001 ∈ S :=
      force_of_bad 544001 71 prime_544001 (by norm_num) hd
        (by norm_num) (by norm_num) (by norm_num)
        (not_dvd 71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by norm_num)
    exact ⟨toSq _ hS', card4_of 544001 hS' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · intro hnot274
    have h274d : 274177 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_odd_mul_64 (q := 1) h64 (by norm_num) (one_dvd _)
        (dvd_pow_add_one_zmod (by reduce_mod_char))
    have hnotS : 274177 ∉ S := fun hx => hnot274 (toSq _ hx)
    have h274P := S5 274177 prime_274177 (by norm_num) hnotS h274d
    exact ((hmem 274177).mp h274P).2.2.1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, fun n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
    h223 h991 h1783 h48 hk hc h128 hpair => ?_⟩
  obtain ⟨hF6, hF6e, hc3, hnot3, h5a, h7a, h13a, h17a, h274s⟩ :=
    f6_structure h hS hadm1 hadm2 hres hl h48 hk h128 hpair
  by_cases h274 : 274177 ^ 2 ∣ n
  · exact (hA1 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
      h223 h991 h1783 h48 hk hc h128 h274 hF6 hF6e hc3 hnot3 h5a h7a h13a h17a).trans (le_max_left _ _)
  · have h137 : 137089 ^ 2 ∣ n := hpair.resolve_left h274
    exact (hA2 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
      h223 h991 h1783 h48 hk hc h128 h137 h274 (h274s h274) hF6 hF6e hc3 hnot3 h5a h7a h13a h17a).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R2
