import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R2
-- Complementary split of step H1 (19423-divisible thin branch, all repeated primes >= 25000):
-- proves 13 unconditional 25000-gap a-exclusions, proves the infinite QR+LTE forcing family on a,
-- and splits orthogonally on S.card into S = {65537}, (S.card = 1 ∧ 256 | a), and 2 <= S.card.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.Erdos1052C17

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
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    (∀ d ∈ ({48, 112, 192, 272, 496, 832, 896, 1152, 1472, 1920, 1984, 2432, 3328} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    S = {65537} → padicValNat 2 n % 32 = 16 → Even (n.factorization 65537) →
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
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    (∀ d ∈ ({48, 112, 192, 272, 496, 832, 896, 1152, 1472, 1920, 1984, 2432, 3328} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    S.card = 1 → 256 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

def H3 : Prop :=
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
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    (∀ d ∈ ({48, 112, 192, 272, 496, 832, 896, 1152, 1472, 1920, 1984, 2432, 3328} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    2 ≤ S.card →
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

theorem odd_mult_two {c m : ℕ} (hm : Odd m) : 2 ^ c + 1 ∣ 2 ^ (c * m) + 1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (2 ^ c) 1 hm
  rwa [one_pow, ← pow_mul] at h

theorem dvd_of_odd_mul_two {p c m : ℕ} (hm : m % (2 * c) = c)
    (hp : p ∣ 2 ^ c + 1) : p ∣ 2 ^ m + 1 := by
  have hdm := Nat.div_add_mod m (2 * c)
  rw [hm] at hdm
  have e : m = c * (2 * (m / (2 * c)) + 1) := by linarith
  rw [e]
  exact hp.trans (odd_mult_two ⟨m / (2 * c), rfl⟩)

theorem prime_65537 : Nat.Prime 65537 := by
  apply lucas_primality 65537 (3 : ZMod 65537)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 65537 - 1 = 2 ^ 16 := by norm_num
    rw [heq] at hqd
    have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
    subst hq_eq
    have hv : (3 : ZMod 65537) ^ ((65537 - 1) / 2) = (65536 : ZMod 65537) := by reduce_mod_char
    rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem sq_dvd_pow_add_one_mul {r d : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ 2 ^ d + 1) :
    r ^ 2 ∣ 2 ^ (r * d) + 1 := by
  have hodd : Odd r := hr.odd_of_ne_two hr2
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  obtain ⟨k, hk⟩ := hd
  rw [← Int.natCast_dvd_natCast]
  push_cast
  have hx : (2 : ℤ) ^ d = (r : ℤ) * (k : ℤ) - 1 := by
    have hk' : (2 : ℤ) ^ d + 1 = (r : ℤ) * (k : ℤ) := by exact_mod_cast hk
    linarith
  rw [mul_comm r d, pow_mul, hx, sub_eq_add_neg, add_pow]
  have hsplit : ∑ m ∈ Finset.range (r + 1), ((r : ℤ) * k) ^ m * (-1) ^ (r - m) * (r.choose m : ℤ) =
      (-1 : ℤ) ^ r + ((r : ℤ) * k) * (-1) ^ (r - 1) * (r : ℤ) +
      ∑ m ∈ Finset.range (r - 1),
        ((r : ℤ) * k) ^ (m + 2) * (-1) ^ (r - (m + 2)) * (r.choose (m + 2) : ℤ) := by
    have h1 : r + 1 = (r - 1) + 1 + 1 := by omega
    rw [h1, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
    ring_nf
    rw [Nat.choose_one_right]
    ring
  rw [hsplit, hodd.neg_one_pow]
  have hcancel : (-1 + (r : ℤ) * k * (-1) ^ (r - 1) * r +
      ∑ m ∈ Finset.range (r - 1),
        ((r : ℤ) * k) ^ (m + 2) * (-1) ^ (r - (m + 2)) * (r.choose (m + 2) : ℤ)) + 1 =
      (r : ℤ) ^ 2 * (k * (-1) ^ (r - 1)) +
      ∑ m ∈ Finset.range (r - 1),
        ((r : ℤ) * k) ^ (m + 2) * (-1) ^ (r - (m + 2)) * (r.choose (m + 2) : ℤ) := by ring
  rw [hcancel]
  apply dvd_add (dvd_mul_right _ _)
  apply Finset.dvd_sum
  intro m _
  have hm : ((r : ℤ) * k) ^ (m + 2) = (r : ℤ) ^ 2 * ((r : ℤ) ^ m * (k : ℤ) ^ (m + 2)) := by
    rw [mul_pow, pow_add]; ring
  rw [hm]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

theorem qr_two_dvd {r : ℕ} (hr : r.Prime) (hrmod : r % 8 = 3 ∨ r % 8 = 5) :
    r ∣ 2 ^ ((r - 1) / 2) + 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by omega
  have hleg : legendreSym r 2 = -1 := by
    rw [legendreSym.at_two hr2]
    rcases hrmod with h3 | h5
    · have hr8 : ((r : ℕ) : ZMod 8) = ((3 : ℕ) : ZMod 8) :=
        (ZMod.natCast_eq_natCast_iff' r 3 8).mpr (by omega)
      rw [hr8]; decide
    · have hr8 : ((r : ℕ) : ZMod 8) = ((5 : ℕ) : ZMod 8) :=
        (ZMod.natCast_eq_natCast_iff' r 5 8).mpr (by omega)
      rw [hr8]; decide
  have hpow := legendreSym.eq_pow r 2
  rw [hleg] at hpow
  have h1 : (2 : ZMod r) ^ ((r - 1) / 2) = -1 := by
    have hdiv : r / 2 = (r - 1) / 2 := by omega
    rw [hdiv] at hpow
    simpa using hpow.symm
  apply dvd_pow_add_one_zmod
  rw [h1]
  ring

theorem mod_double_zero {a k k2 : ℕ} (hk : 2 * k = k2) (h1 : a % k = 0) (h2 : a % k2 ≠ k) :
    a % k2 = 0 := by
  have hdm := Nat.div_add_mod a k
  rw [h1, add_zero] at hdm
  have hparity := Nat.mod_two_eq_zero_or_one (a / k)
  rcases hparity with hp | hp
  · have hq : a / k = 2 * ((a / k) / 2) := by omega
    have ha : a = k2 * ((a / k) / 2) := by rw [← hk]; nlinarith
    rw [ha, Nat.mul_mod_right]
  · have hq : a / k = 2 * ((a / k) / 2) + 1 := by omega
    have ha : a = k2 * ((a / k) / 2) + k := by rw [← hk]; nlinarith
    have hm : a % k2 = k % k2 := by rw [ha, Nat.mul_add_mod]
    have hlt : k < k2 := by
      have : k ≠ 0 := by intro h0; subst h0; simp at hk; subst hk; simp at hdm; exact h2 (by simp [hdm.symm])
      omega
    rw [Nat.mod_eq_of_lt hlt] at hm
    exact absurd hm h2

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

theorem prime_137089 : Nat.Prime 137089 := by
  apply lucas_primality 137089 (11 : ZMod 137089)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 137089 - 1 = 2 ^ 7 * 3 ^ 2 * 7 * 17 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        rcases hq.dvd_mul.mp hqd with hqd | hright
        ·
          have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
          subst hq_eq
          have hv : (11 : ZMod 137089) ^ ((137089 - 1) / 2) = (137088 : ZMod 137089) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
        · have hq_eq : q = 3 := prime_dvd_pow_eq hq (by norm_num) hright
          subst hq_eq
          have hv : (11 : ZMod 137089) ^ ((137089 - 1) / 3) = (96315 : ZMod 137089) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
        subst hq_eq
        have hv : (11 : ZMod 137089) ^ ((137089 - 1) / 7) = (132501 : ZMod 137089) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
      subst hq_eq
      have hv : (11 : ZMod 137089) ^ ((137089 - 1) / 17) = (27933 : ZMod 137089) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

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

theorem prime_1896229 : Nat.Prime 1896229 := by
  apply lucas_primality 1896229 (2 : ZMod 1896229)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 1896229 - 1 = 2 ^ 2 * 3 ^ 2 * 52673 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
        subst hq_eq
        have hv : (2 : ZMod 1896229) ^ ((1896229 - 1) / 2) = (1896228 : ZMod 1896229) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 3 := prime_dvd_pow_eq hq (by norm_num) hright
        subst hq_eq
        have hv : (2 : ZMod 1896229) ^ ((1896229 - 1) / 3) = (1634291 : ZMod 1896229) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 52673 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
      subst hq_eq
      have hv : (2 : ZMod 1896229) ^ ((1896229 - 1) / 52673) = (137776 : ZMod 1896229) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_18533742247 : Nat.Prime 18533742247 := by
  apply lucas_primality 18533742247 (6 : ZMod 18533742247)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 18533742247 - 1 = 2 * 3 ^ 3 * 181 * 1896229 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        rcases hq.dvd_mul.mp hqd with hqd | hright
        ·
          have hq_eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqd
          subst hq_eq
          have hv : (6 : ZMod 18533742247) ^ ((18533742247 - 1) / 2) = (18533742246 : ZMod 18533742247) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
        · have hq_eq : q = 3 := prime_dvd_pow_eq hq (by norm_num) hright
          subst hq_eq
          have hv : (6 : ZMod 18533742247) ^ ((18533742247 - 1) / 3) = (17436423204 : ZMod 18533742247) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 181 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
        subst hq_eq
        have hv : (6 : ZMod 18533742247) ^ ((18533742247 - 1) / 181) = (4318986892 : ZMod 18533742247) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 1896229 := (Nat.prime_dvd_prime_iff_eq hq prime_1896229).mp hright
      subst hq_eq
      have hv : (6 : ZMod 18533742247) ^ ((18533742247 - 1) / 1896229) = (16378712013 : ZMod 18533742247) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  apply lucas_primality 116503103764643 (2 : ZMod 116503103764643)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 116503103764643 - 1 = 2 * 7 * 449 * 18533742247 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        rcases hq.dvd_mul.mp hqd with hqd | hright
        ·
          have hq_eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqd
          subst hq_eq
          have hv : (2 : ZMod 116503103764643) ^ ((116503103764643 - 1) / 2) = (116503103764642 : ZMod 116503103764643) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
        · have hq_eq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
          subst hq_eq
          have hv : (2 : ZMod 116503103764643) ^ ((116503103764643 - 1) / 7) = (10593569056013 : ZMod 116503103764643) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 449 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
        subst hq_eq
        have hv : (2 : ZMod 116503103764643) ^ ((116503103764643 - 1) / 449) = (12829831376547 : ZMod 116503103764643) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 18533742247 := (Nat.prime_dvd_prime_iff_eq hq prime_18533742247).mp hright
      subst hq_eq
      have hv : (2 : ZMod 116503103764643) ^ ((116503103764643 - 1) / 18533742247) = (65489195555553 : ZMod 116503103764643) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  apply lucas_primality 59649589127497217 (3 : ZMod 59649589127497217)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 59649589127497217 - 1 = 2 ^ 9 * 116503103764643 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
      subst hq_eq
      have hv : (3 : ZMod 59649589127497217) ^ ((59649589127497217 - 1) / 2) = (59649589127497216 : ZMod 59649589127497217) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 116503103764643 := (Nat.prime_dvd_prime_iff_eq hq prime_116503103764643).mp hright
      subst hq_eq
      have hv : (3 : ZMod 59649589127497217) ^ ((59649589127497217 - 1) / 116503103764643) = (20416608684428934 : ZMod 59649589127497217) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_6939437 : Nat.Prime 6939437 := by
  apply lucas_primality 6939437 (2 : ZMod 6939437)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 6939437 - 1 = 2 ^ 2 * 7 * 139 * 1783 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        rcases hq.dvd_mul.mp hqd with hqd | hright
        ·
          have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
          subst hq_eq
          have hv : (2 : ZMod 6939437) ^ ((6939437 - 1) / 2) = (6939436 : ZMod 6939437) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
        · have hq_eq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
          subst hq_eq
          have hv : (2 : ZMod 6939437) ^ ((6939437 - 1) / 7) = (4173844 : ZMod 6939437) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 139 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
        subst hq_eq
        have hv : (2 : ZMod 6939437) ^ ((6939437 - 1) / 139) = (4771566 : ZMod 6939437) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 1783 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
      subst hq_eq
      have hv : (2 : ZMod 6939437) ^ ((6939437 - 1) / 1783) = (1814079 : ZMod 6939437) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_55515497 : Nat.Prime 55515497 := by
  apply lucas_primality 55515497 (3 : ZMod 55515497)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 55515497 - 1 = 2 ^ 3 * 6939437 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
      subst hq_eq
      have hv : (3 : ZMod 55515497) ^ ((55515497 - 1) / 2) = (55515496 : ZMod 55515497) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 6939437 := (Nat.prime_dvd_prime_iff_eq hq prime_6939437).mp hright
      subst hq_eq
      have hv : (3 : ZMod 55515497) ^ ((55515497 - 1) / 6939437) = (6561 : ZMod 55515497) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_733803839347 : Nat.Prime 733803839347 := by
  apply lucas_primality 733803839347 (2 : ZMod 733803839347)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 733803839347 - 1 = 2 * 3 * 2203 * 55515497 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        rcases hq.dvd_mul.mp hqd with hqd | hright
        ·
          have hq_eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqd
          subst hq_eq
          have hv : (2 : ZMod 733803839347) ^ ((733803839347 - 1) / 2) = (733803839346 : ZMod 733803839347) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
        · have hq_eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
          subst hq_eq
          have hv : (2 : ZMod 733803839347) ^ ((733803839347 - 1) / 3) = (401179229705 : ZMod 733803839347) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 2203 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
        subst hq_eq
        have hv : (2 : ZMod 733803839347) ^ ((733803839347 - 1) / 2203) = (589562106673 : ZMod 733803839347) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 55515497 := (Nat.prime_dvd_prime_iff_eq hq prime_55515497).mp hright
      subst hq_eq
      have hv : (2 : ZMod 733803839347) ^ ((733803839347 - 1) / 55515497) = (232562832822 : ZMod 733803839347) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  apply lucas_primality 5704689200685129054721 (21 : ZMod 5704689200685129054721)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 5704689200685129054721 - 1 = 2 ^ 9 * 3 ^ 5 * 5 * 12497 * 733803839347 := by norm_num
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
            have hv : (21 : ZMod 5704689200685129054721) ^ ((5704689200685129054721 - 1) / 2) = (5704689200685129054720 : ZMod 5704689200685129054721) := by reduce_mod_char
            rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
          · have hq_eq : q = 3 := prime_dvd_pow_eq hq (by norm_num) hright
            subst hq_eq
            have hv : (21 : ZMod 5704689200685129054721) ^ ((5704689200685129054721 - 1) / 3) = (2079877874432748107725 : ZMod 5704689200685129054721) := by reduce_mod_char
            rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
        · have hq_eq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
          subst hq_eq
          have hv : (21 : ZMod 5704689200685129054721) ^ ((5704689200685129054721 - 1) / 5) = (10029027896913374990 : ZMod 5704689200685129054721) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 12497 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
        subst hq_eq
        have hv : (21 : ZMod 5704689200685129054721) ^ ((5704689200685129054721 - 1) / 12497) = (1509085296944985134886 : ZMod 5704689200685129054721) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 733803839347 := (Nat.prime_dvd_prime_iff_eq hq prime_733803839347).mp hright
      subst hq_eq
      have hv : (21 : ZMod 5704689200685129054721) ^ ((5704689200685129054721 - 1) / 733803839347) = (5188443542004454288865 : ZMod 5704689200685129054721) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem thin_19423_structure {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h19 : 19 ∣ n) (h223 : 223 ∣ n)
    (hres : ∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z))
    (h16 : 16 ∣ padicValNat 2 n) (h64 : padicValNat 2 n % 64 ≠ 32)
    (h48 : 48 ≤ padicValNat 2 n)
    (h25k : ∀ z ∈ S, 25000 ≤ z)
    (hgap : ∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) :
    (∀ d ∈ ({48, 112, 192, 272, 496, 832, 896, 1152, 1472, 1920, 1984, 2432, 3328} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) ∧
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) ∧
    ((S = {65537} ∧ padicValNat 2 n % 32 = 16 ∧ Even (n.factorization 65537)) ∨
      (S.card = 1 ∧ 256 ∣ padicValNat 2 n) ∨
      2 ≤ S.card) := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have not_S_of_lt25k : ∀ q : ℕ, q < 25000 → q ∉ S := fun q hlt hqS =>
    absurd (h25k q hqS) (by omega)
  have not_dvd_25k : ∀ q : ℕ, q.Prime → q < 25000 →
      q ≠ 2 → q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → q ≠ 607 → q ≠ 3967 →
      q ≠ 7933 → q ≠ 19423 → ¬ q ∣ n := by
    intro q hq hlt h2' h3' h5' h7' h19' h31' h223' h607' h3967' h7933' h19423' hqd
    have hnsq : ¬ q ^ 2 ∣ n := fun hsq => not_S_of_lt25k q hlt ((hS q).mpr ⟨hq, h2', hsq⟩)
    rcases hgap q hq hqd hnsq (lt_trans hlt (by norm_num)) with
      e | e | e | e | e | e | e | e | e | e | e
    · exact h2' e
    · exact h3' e
    · exact h5' e
    · exact h7' e
    · exact h19' e
    · exact h31' e
    · exact h223' e
    · exact h607' e
    · exact h3967' e
    · exact h7933' e
    · exact h19423' e
  have dvd_n_of_seed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 2 ^ padicValNat 2 n + 1 → q ∣ n := by
    intro q hq hq2 hqd
    by_cases hqS : q ∈ S
    · exact (dvd_pow_self q (by decide : 2 ≠ 0)).trans ((hS q).mp hqS).2.2
    · exact ((hmem q).mp (S5 q hq hq2 hqS hqd)).2.2.1
  have dvd_sq_of_seed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ 2 ^ padicValNat 2 n + 1 → q ∈ S := by
    intro q hq hq2 hq2d
    by_contra hqS
    have hqP := S5 q hq hq2 hqS ((dvd_pow_self q (by decide : 2 ≠ 0)).trans hq2d)
    have hcop2 : Nat.Coprime (q ^ 2) (2 ^ (padicValNat 2 n + 1)) :=
      ((Nat.coprime_two_right.mpr (hq.odd_of_ne_two hq2)).pow_left 2).pow_right _
    have hcopK : Nat.Coprime (q ^ 2) K := by
      apply Nat.Coprime.pow_left
      rw [hq.coprime_iff_not_dvd]
      exact fun hqK => hqS (hK q hq hqK)
    have hq2_rhs : q ^ 2 ∣ 2 ^ (padicValNat 2 n + 1) * K * ∏ p ∈ P, p := by
      rw [← E]
      exact (hq2d.trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
    have hq2_P : q ^ 2 ∣ ∏ p ∈ P, p := (hcop2.mul_right hcopK).dvd_of_dvd_mul_left hq2_rhs
    rw [← Finset.mul_prod_erase P (fun p => p) hqP] at hq2_P
    have hq_erase : q ∣ ∏ p ∈ P.erase q, p := by
      have : q * q ∣ q * ∏ p ∈ P.erase q, p := by simpa [sq] using hq2_P
      exact (Nat.mul_dvd_mul_iff_left hq.pos).mp this
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hq_erase
    exact Finset.ne_of_mem_erase hp ((Nat.prime_dvd_prime_iff_eq hq (hP p (Finset.mem_of_mem_erase hp)).1).mp hqp).symm
  have force_of_bad : ∀ (p q : ℕ), p.Prime → p ≠ 2 → p ∣ 2 ^ padicValNat 2 n + 1 →
      q.Prime → q ≠ 2 → q < 2100 → ¬ q ∣ n → q ∣ p + 1 → p ∈ S := by
    intro p q hp hp2 hpd hq hq2 hqlt hqnd hqp
    by_contra hpS
    have hpP := S5 p hp hp2 hpS hpd
    have hqP := S1 q hq hq2 (big_notMem hNb hqlt) p hpP hqp
    exact hqnd ((hmem q).mp hqP).2.2.1
  have force_of_S2 : ∀ (p q r : ℕ), p.Prime → p ≠ 2 → p ∣ 2 ^ padicValNat 2 n + 1 →
      q.Prime → q ≠ 2 → q < 2100 → r ∈ P → p ≠ r → q ∣ p + 1 → q ∣ r + 1 → p ∈ S := by
    intro p q r hp hp2 hpd hq hq2 hqlt hrP hne hqp hqr
    by_contra hpS
    have hpP := S5 p hp hp2 hpS hpd
    exact hne (S2 q hq hq2 (big_notMem hNb hqlt) p hpP r hrP hqp hqr)
  have kill_d : ∀ (d p : ℕ), p.Prime → p < 25000 →
      p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 7 → p ≠ 19 → p ≠ 31 → p ≠ 223 → p ≠ 607 → p ≠ 3967 →
      p ≠ 7933 → p ≠ 19423 → p ∣ 2 ^ d + 1 → padicValNat 2 n % (2 * d) ≠ d := by
    intro d p hp hlt h2' h3' h5' h7' h19' h31' h223' h607' h3967' h7933' h19423' hpd hm
    exact not_dvd_25k p hp hlt h2' h3' h5' h7' h19' h31' h223' h607' h3967' h7933' h19423'
      (dvd_n_of_seed p hp h2' (dvd_of_odd_mul_two hm hpd))
  have hD : ∀ d ∈ ({48, 112, 192, 272, 496, 832, 896, 1152, 1472, 1920, 1984, 2432, 3328} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact kill_d 48 193 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one_zmod (by reduce_mod_char))
    · exact kill_d 112 449 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one_zmod (by reduce_mod_char))
    · exact kill_d 192 769 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one_zmod (by reduce_mod_char))
    · exact kill_d 272 5441 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one_zmod (by reduce_mod_char))
    · exact kill_d 496 5953 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one_zmod (by reduce_mod_char))
    · exact kill_d 832 3329 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one_zmod (by reduce_mod_char))
    · exact kill_d 896 10753 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one_zmod (by reduce_mod_char))
    · exact kill_d 1152 18433 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one_zmod (by reduce_mod_char))
    · exact kill_d 1472 11777 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one_zmod (by reduce_mod_char))
    · exact kill_d 1920 7681 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one_zmod (by reduce_mod_char))
    · exact kill_d 1984 7937 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one_zmod (by reduce_mod_char))
    · exact kill_d 2432 19457 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one_zmod (by reduce_mod_char))
    · exact kill_d 3328 13313 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (dvd_pow_add_one_zmod (by reduce_mod_char))
  have hqr2 : ∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S) := by
    intro r hr hrmod
    have hr2 : r ≠ 2 := by omega
    have h2d : 2 * ((r - 1) / 2) = r - 1 := by rcases hrmod with h | h <;> omega
    have h2rd : 2 * (r * ((r - 1) / 2)) = r * (r - 1) := by
      rw [← mul_assoc, mul_comm 2 r, mul_assoc, h2d]
    constructor
    · intro hmod
      have hmod' : padicValNat 2 n % (2 * ((r - 1) / 2)) = (r - 1) / 2 := by rwa [h2d]
      exact dvd_n_of_seed r hr hr2 (dvd_of_odd_mul_two hmod' (qr_two_dvd hr hrmod))
    · intro hmod
      have hmod' : padicValNat 2 n % (2 * (r * ((r - 1) / 2))) = r * ((r - 1) / 2) := by rwa [h2rd]
      exact dvd_sq_of_seed r hr hr2
        (dvd_of_odd_mul_two hmod' (sq_dvd_pow_add_one_mul hr hr2 (qr_two_dvd hr hrmod)))
  refine ⟨hD, hqr2, ?_⟩
  by_cases hc2 : 2 ≤ S.card
  · exact Or.inr (Or.inr hc2)
  · obtain ⟨z0, hz0S, -, -⟩ := (hres S subset_rfl hNS hadm2).1
    have hc1 : S.card = 1 := by
      have := Finset.card_pos.mpr ⟨z0, hz0S⟩
      omega
    have hnot11 : ¬ 11 ∣ n := not_dvd_25k 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hnot109 : ¬ 109 ∣ n := not_dvd_25k 109 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hnot733 : ¬ 733 ∣ n := not_dvd_25k 733 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have F4 : padicValNat 2 n % 32 = 16 → 65537 ∈ S := fun ha32 =>
      force_of_bad 65537 11 prime_65537 (by norm_num)
        (dvd_of_odd_mul_two (c := 16) ha32 (by norm_num))
        (by norm_num) (by norm_num) (by norm_num) hnot11 (by norm_num)
    have F6 : padicValNat 2 n % 128 = 64 → 274177 ∈ S ∨ 137089 ∈ S := fun ha128 => by
      by_contra hN
      rw [not_or] at hN
      have hd : 274177 ∣ 2 ^ padicValNat 2 n + 1 :=
        dvd_of_odd_mul_two (c := 64) ha128 (dvd_pow_add_one_zmod (by reduce_mod_char))
      have hp := S5 274177 prime_274177 (by norm_num) hN.1 hd
      have hp2 := S1 137089 prime_137089 (by norm_num) hN.2 274177 hp (by norm_num)
      exact absurd (S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num))
        137089 hp2 19 m19 (by norm_num) (by norm_num)) (by norm_num)
    have card_ge2_contra : ∀ p1 p2 : ℕ, p1 ∈ S → p2 ∈ S → p1 ≠ p2 → False := by
      intro p1 p2 h1 h2' hne
      have hsub : ({p1, p2} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at this
      omega
    by_cases ha32 : padicValNat 2 n % 32 = 16
    · have h65S : 65537 ∈ S := F4 ha32
      have hSeq : S = {65537} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h65S) (by simp [hc1])).symm
      have h65e : Even (n.factorization 65537) := (hres S subset_rfl hNS hadm2).2 65537 h65S (by norm_num)
      exact Or.inl ⟨hSeq, ha32, h65e⟩
    · have hm16 : padicValNat 2 n % 16 = 0 := Nat.mod_eq_zero_of_dvd h16
      have hm32 : padicValNat 2 n % 32 = 0 := mod_double_zero rfl hm16 ha32
      have hm64 : padicValNat 2 n % 64 = 0 := mod_double_zero rfl hm32 h64
      have hnot128 : padicValNat 2 n % 128 ≠ 64 := fun ha128 => by
        have hF6_2 : 67280421310721 ∈ S :=
          force_of_bad 67280421310721 109 prime_67280421310721 (by norm_num)
            (dvd_of_odd_mul_two (c := 64) ha128 (dvd_pow_add_one_zmod (by reduce_mod_char)))
            (by norm_num) (by norm_num) (by norm_num) hnot109 (by norm_num)
        rcases F6 ha128 with h274 | h137
        · exact card_ge2_contra 274177 67280421310721 h274 hF6_2 (by norm_num)
        · exact card_ge2_contra 137089 67280421310721 h137 hF6_2 (by norm_num)
      have hm128 : padicValNat 2 n % 128 = 0 := mod_double_zero rfl hm64 hnot128
      have hnot256 : padicValNat 2 n % 256 ≠ 128 := fun ha256 => by
        have hF7_1 : 59649589127497217 ∈ S :=
          force_of_bad 59649589127497217 733 prime_59649589127497217 (by norm_num)
            (dvd_of_odd_mul_two (c := 128) ha256 (dvd_pow_add_one_zmod (by reduce_mod_char)))
            (by norm_num) (by norm_num) (by norm_num) hnot733 (by norm_num)
        have hF7_2 : 5704689200685129054721 ∈ S :=
          force_of_S2 5704689200685129054721 7 223 prime_5704689200685129054721 (by norm_num)
            (dvd_of_odd_mul_two (c := 128) ha256 (dvd_pow_add_one_zmod (by reduce_mod_char)))
            (by norm_num) (by norm_num) (by norm_num) m223 (by norm_num) (by norm_num) (by norm_num)
        exact card_ge2_contra 59649589127497217 5704689200685129054721 hF7_1 hF7_2 (by norm_num)
      have hm256 : padicValNat 2 n % 256 = 0 := mod_double_zero rfl hm128 hnot256
      exact Or.inr (Or.inl ⟨hc1, Nat.dvd_of_mod_eq_zero hm256⟩)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), fun n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31
    h223 h607 h3967 h48 hthin h25k h8191 h7933 h19423 hgap => ?_⟩
  obtain ⟨hD, hqr2, hcases⟩ :=
    thin_19423_structure h hS hadm1 hadm2 h19 h223 hres h16 h64 h48 h25k hgap
  rcases hcases with ⟨hSeq, ha32, h65e⟩ | ⟨hc1, h256⟩ | hc2
  · exact (hA1 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31
      h223 h607 h3967 h48 hthin h25k h8191 h7933 h19423 hgap hD hqr2 hSeq ha32 h65e).trans (le_max_left _ _)
  · exact (hA2 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31
      h223 h607 h3967 h48 hthin h25k h8191 h7933 h19423 hgap hD hqr2 hc1 h256).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hA3 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31
      h223 h607 h3967 h48 hthin h25k h8191 h7933 h19423 hgap hD hqr2 hc2).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2
