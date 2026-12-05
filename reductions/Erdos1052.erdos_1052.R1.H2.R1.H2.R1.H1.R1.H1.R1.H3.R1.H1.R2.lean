import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R2
-- Complementary split of step H1 (a = 16 mod 32, 65537^2 | n):
-- proves ¬ 3 | a, ¬ 7 | a, 16 | v_65537(n), (v_65537(n) % 32 = 16 or 128 | v_65537(n)),
-- and splits orthogonally on a into 5 | a, 11 | a, and ¬ 5 | a ∧ ¬ 11 | a.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2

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
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    16 ∣ n.factorization 65537 →
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    5 ∣ padicValNat 2 n → 414721 ^ 2 ∣ n → 3 ≤ S.card →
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
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    16 ∣ n.factorization 65537 →
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    ¬ 5 ∣ padicValNat 2 n → 11 ∣ padicValNat 2 n →
    5304641 ^ 2 ∣ n → Even (n.factorization 5304641) → 3 ≤ S.card →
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
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    16 ∣ n.factorization 65537 →
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    ¬ 5 ∣ padicValNat 2 n → ¬ 11 ∣ padicValNat 2 n →
    (17 ∣ padicValNat 2 n → 5441 ^ 2 ∣ n ∧ Even (n.factorization 5441)) →
    padicValNat 2 n ≤ A

theorem zmod_ne_one {p v : ℕ} (hv1 : 1 < v) (hvp : v < p) : (v : ZMod p) ≠ 1 := by
  intro h
  have h1 : ((v : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rw [Nat.mod_eq_of_lt hvp, Nat.mod_eq_of_lt (by omega)] at h1
  omega

theorem prime_dvd_pow_eq {q r k : ℕ} (hq : q.Prime) (hr : r.Prime) (h : q ∣ r ^ k) : q = r :=
  (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow h)

theorem dvd_pow_add_one_zmod {b p d : ℕ} (h : (b : ZMod p) ^ d + 1 = 0) : p ∣ b ^ d + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h

theorem zmod_sq {p : ℕ} {a b c : ZMod p} {k k2 : ℕ} (hk : 2 * k = k2) (h1 : a ^ k = b) (h2 : b * b = c) :
    a ^ k2 = c := by
  rw [← hk, mul_comm, pow_mul, h1, sq, h2]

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

theorem dvd_17_65537_4 : 17 ∣ 65537 ^ 4 + 1 := by
  have h1 : (65537 : ZMod 17) ^ 1 = 2 := by reduce_mod_char
  have h2 : (65537 : ZMod 17) ^ 2 = 4 := zmod_sq rfl h1 (by reduce_mod_char)
  have h4 : (65537 : ZMod 17) ^ 4 = 16 := zmod_sq rfl h2 (by reduce_mod_char)
  exact dvd_pow_add_one_zmod (by change (65537 : ZMod 17) ^ 4 + 1 = 0; rw [h4]; reduce_mod_char)

theorem dvd_257_65537_8 : 257 ∣ 65537 ^ 8 + 1 := by
  have h1 : (65537 : ZMod 257) ^ 1 = 2 := by reduce_mod_char
  have h2 : (65537 : ZMod 257) ^ 2 = 4 := zmod_sq rfl h1 (by reduce_mod_char)
  have h4 : (65537 : ZMod 257) ^ 4 = 16 := zmod_sq rfl h2 (by reduce_mod_char)
  have h8 : (65537 : ZMod 257) ^ 8 = 256 := zmod_sq rfl h4 (by reduce_mod_char)
  exact dvd_pow_add_one_zmod (by change (65537 : ZMod 257) ^ 8 + 1 = 0; rw [h8]; reduce_mod_char)

theorem dvd_1409_65537_32 : 1409 ∣ 65537 ^ 32 + 1 := by
  have h1 : (65537 : ZMod 1409) ^ 1 = 723 := by reduce_mod_char
  have h2 : (65537 : ZMod 1409) ^ 2 = 1399 := zmod_sq rfl h1 (by reduce_mod_char)
  have h4 : (65537 : ZMod 1409) ^ 4 = 100 := zmod_sq rfl h2 (by reduce_mod_char)
  have h8 : (65537 : ZMod 1409) ^ 8 = 137 := zmod_sq rfl h4 (by reduce_mod_char)
  have h16 : (65537 : ZMod 1409) ^ 16 = 452 := zmod_sq rfl h8 (by reduce_mod_char)
  have h32 : (65537 : ZMod 1409) ^ 32 = 1408 := zmod_sq rfl h16 (by reduce_mod_char)
  exact dvd_pow_add_one_zmod (by change (65537 : ZMod 1409) ^ 32 + 1 = 0; rw [h32]; reduce_mod_char)

theorem dvd_641_65537_64 : 641 ∣ 65537 ^ 64 + 1 := by
  have h1 : (65537 : ZMod 641) ^ 1 = 155 := by reduce_mod_char
  have h2 : (65537 : ZMod 641) ^ 2 = 308 := zmod_sq rfl h1 (by reduce_mod_char)
  have h4 : (65537 : ZMod 641) ^ 4 = 637 := zmod_sq rfl h2 (by reduce_mod_char)
  have h8 : (65537 : ZMod 641) ^ 8 = 16 := zmod_sq rfl h4 (by reduce_mod_char)
  have h16 : (65537 : ZMod 641) ^ 16 = 256 := zmod_sq rfl h8 (by reduce_mod_char)
  have h32 : (65537 : ZMod 641) ^ 32 = 154 := zmod_sq rfl h16 (by reduce_mod_char)
  have h64 : (65537 : ZMod 641) ^ 64 = 640 := zmod_sq rfl h32 (by reduce_mod_char)
  exact dvd_pow_add_one_zmod (by change (65537 : ZMod 641) ^ 64 + 1 = 0; rw [h64]; reduce_mod_char)

theorem odd_mult_base {b c m : ℕ} (hm : Odd m) : b ^ c + 1 ∣ b ^ (c * m) + 1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (b ^ c) 1 hm
  rwa [one_pow, ← pow_mul] at h

theorem dvd_base_of_mod {b p c e : ℕ} (he : e % (2 * c) = c)
    (hp : p ∣ b ^ c + 1) : p ∣ b ^ e + 1 := by
  have hdm := Nat.div_add_mod e (2 * c)
  rw [he] at hdm
  have heq : e = c * (2 * (e / (2 * c)) + 1) := by linarith
  rw [heq]
  exact hp.trans (odd_mult_base ⟨e / (2 * c), rfl⟩)

theorem dvd_odd_mul_16 {p q a : ℕ} (ha : a % 32 = 16) (hqodd : q % 2 = 1) (hqa : q ∣ a)
    (hp : p ∣ 2 ^ (16 * q) + 1) : p ∣ 2 ^ a + 1 := by
  have h16 : 16 ∣ a := by omega
  have hcop : Nat.Coprime 16 q := by
    have h2q : Nat.Coprime 2 q := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hqodd)
    simpa [show (16 : ℕ) = 2 ^ 4 by norm_num] using h2q.pow_left 4
  obtain ⟨m, hm⟩ := hcop.mul_dvd_of_dvd_of_dvd h16 hqa
  have hmodd : Odd m := by
    rw [Nat.odd_iff]
    by_contra he
    have hm2 : 2 ∣ m := by omega
    obtain ⟨t, rfl⟩ := hm2
    have : 32 ∣ a := ⟨q * t, by rw [hm]; ring⟩
    omega
  rw [hm]
  exact hp.trans (odd_mult hmodd)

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

theorem e_classify {e : ℕ} (he2 : Even e) (h4 : e % 4 ≠ 2) (h8 : e % 8 ≠ 4)
    (h16 : e % 16 ≠ 8) (h64 : e % 64 ≠ 32) (h128 : e % 128 ≠ 64) :
    16 ∣ e ∧ (e % 32 = 16 ∨ 128 ∣ e) := by
  have m2 : e % 2 = 0 := by obtain ⟨k, rfl⟩ := he2; omega
  have m4 : e % 4 = 0 := mod_double_zero rfl m2 h4
  have m8 : e % 8 = 0 := mod_double_zero rfl m4 h8
  have m16 : e % 16 = 0 := mod_double_zero rfl m8 h16
  refine ⟨Nat.dvd_of_mod_eq_zero m16, ?_⟩
  by_cases h32 : e % 32 = 16
  · exact Or.inl h32
  · have m32 : e % 32 = 0 := mod_double_zero rfl m16 h32
    have m64 : e % 64 = 0 := mod_double_zero rfl m32 h64
    have m128 : e % 128 = 0 := mod_double_zero rfl m64 h128
    exact Or.inr (Nat.dvd_of_mod_eq_zero m128)

theorem prime_414721 : Nat.Prime 414721 := by
  apply lucas_primality 414721 (13 : ZMod 414721)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 414721 - 1 = 2 ^ 10 * 3 ^ 4 * 5 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
        subst hq_eq
        have hv : (13 : ZMod 414721) ^ ((414721 - 1) / 2) = (414720 : ZMod 414721) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 3 := prime_dvd_pow_eq hq (by norm_num) hright
        subst hq_eq
        have hv : (13 : ZMod 414721) ^ ((414721 - 1) / 3) = (114624 : ZMod 414721) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
      subst hq_eq
      have hv : (13 : ZMod 414721) ^ ((414721 - 1) / 5) = (278647 : ZMod 414721) := by reduce_mod_char
      rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_5304641 : Nat.Prime 5304641 := by
  apply lucas_primality 5304641 (3 : ZMod 5304641)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 5304641 - 1 = 2 ^ 6 * 5 * 11 ^ 2 * 137 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hqd | hright
    ·
      rcases hq.dvd_mul.mp hqd with hqd | hright
      ·
        rcases hq.dvd_mul.mp hqd with hqd | hright
        ·
          have hq_eq : q = 2 := prime_dvd_pow_eq hq (by norm_num) hqd
          subst hq_eq
          have hv : (3 : ZMod 5304641) ^ ((5304641 - 1) / 2) = (5304640 : ZMod 5304641) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
        · have hq_eq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
          subst hq_eq
          have hv : (3 : ZMod 5304641) ^ ((5304641 - 1) / 5) = (2950559 : ZMod 5304641) := by reduce_mod_char
          rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq_eq : q = 11 := prime_dvd_pow_eq hq (by norm_num) hright
        subst hq_eq
        have hv : (3 : ZMod 5304641) ^ ((5304641 - 1) / 11) = (3512727 : ZMod 5304641) := by reduce_mod_char
        rw [hv]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq_eq : q = 137 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hright
      subst hq_eq
      have hv : (3 : ZMod 5304641) ^ ((5304641 - 1) / 137) = (3434466 : ZMod 5304641) := by reduce_mod_char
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

theorem kernel_component_dvd_2n {n z r : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h2 : 2 ∣ n) (hz : z ∈ S) (hrp : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ n) (hrS : r ∉ S) :
    (z ^ n.factorization z + 1) * (r + 1) ∣ 2 * n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ S → n.factorization q = 1 := by
    intro q hq hq2 hqN
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hpos := hqp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hq)
    have : ¬ 2 ≤ n.factorization q := fun he =>
      hqN ((hS q).mpr ⟨hqp, hq2, (hqp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have E_kb := kernel_balance h h2 hs
  have hzinfo := (hS z).mp hz
  have hz_mem : z ∈ (n.primeFactors.erase 2).filter (fun q => q ∈ S) := by
    rw [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors]
    exact ⟨⟨hzinfo.2.1, hzinfo.1, (dvd_pow_self z (by norm_num)).trans hzinfo.2.2, hn0⟩, hz⟩
  have hr_mem : r ∈ (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ S) := by
    rw [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors]
    exact ⟨⟨hr2, hrp, hrn, hn0⟩, hrS⟩
  have h1 : 1 + z ^ n.factorization z ∣
      ∏ q ∈ (n.primeFactors.erase 2).filter (fun q => q ∈ S), (1 + q ^ n.factorization q) :=
    Finset.dvd_prod_of_mem _ hz_mem
  have h2' : r + 1 ∣
      ∏ q ∈ (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ S), (q + 1) :=
    Finset.dvd_prod_of_mem _ hr_mem
  have hmul : (1 + z ^ n.factorization z) * (r + 1) ∣
      (2 ^ n.factorization 2 + 1) *
      (∏ q ∈ (n.primeFactors.erase 2).filter (fun q => q ∈ S), (1 + q ^ n.factorization q)) *
      (∏ q ∈ (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ S), (q + 1)) := by
    have := mul_dvd_mul h1 h2'
    rw [mul_assoc]
    exact this.trans (dvd_mul_left _ _)
  rw [E_kb] at hmul
  have hsplit : (∏ q ∈ (n.primeFactors.erase 2).filter (fun q => q ∈ S), q ^ n.factorization q) *
      (∏ q ∈ (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ S), q ^ n.factorization q) =
      ∏ q ∈ n.primeFactors.erase 2, q ^ n.factorization q :=
    Finset.prod_filter_mul_prod_filter_not _ _ _
  have hp1 : ∏ q ∈ (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ S), q ^ n.factorization q =
      ∏ q ∈ (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ S), q := by
    apply Finset.prod_congr rfl
    intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
    rw [hs q (Finset.mem_of_mem_erase hq1) (Finset.ne_of_mem_erase hq1) hq2, pow_one]
  rw [hp1] at hsplit
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  have hmul2 : 2 ^ n.factorization 2 * ∏ q ∈ n.primeFactors.erase 2, q ^ n.factorization q = n := by
    rw [Finset.mul_prod_erase n.primeFactors (fun q => q ^ n.factorization q) h2pf]
    exact Nat.factorization_prod_pow_eq_self hn0
  have hrhs : 2 ^ (n.factorization 2 + 1) *
      (∏ q ∈ (n.primeFactors.erase 2).filter (fun q => q ∈ S), q ^ n.factorization q) *
      (∏ q ∈ (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ S), q) = 2 * n := by
    calc 2 ^ (n.factorization 2 + 1) *
          (∏ q ∈ (n.primeFactors.erase 2).filter (fun q => q ∈ S), q ^ n.factorization q) *
          (∏ q ∈ (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ S), q)
        = 2 * (2 ^ n.factorization 2 *
          ((∏ q ∈ (n.primeFactors.erase 2).filter (fun q => q ∈ S), q ^ n.factorization q) *
          (∏ q ∈ (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ S), q))) := by
            rw [pow_succ]; ring
      _ = 2 * (2 ^ n.factorization 2 * ∏ q ∈ n.primeFactors.erase 2, q ^ n.factorization q) := by
            rw [hsplit]
      _ = 2 * n := by rw [hmul2]
  rw [hrhs] at hmul
  rwa [Nat.add_comm] at hmul

theorem f4_structure {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hres : ∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z))
    (hl : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h48 : 48 ≤ padicValNat 2 n)
    (hthick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (h16 : padicValNat 2 n % 32 = 16)
    (h65537 : 65537 ^ 2 ∣ n) :
    ¬ 3 ∣ padicValNat 2 n ∧ ¬ 7 ∣ padicValNat 2 n ∧
    16 ∣ n.factorization 65537 ∧
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) ∧
    (5 ∣ padicValNat 2 n → 414721 ^ 2 ∣ n ∧ 3 ≤ S.card) ∧
    (11 ∣ padicValNat 2 n → 5304641 ^ 2 ∣ n ∧ Even (n.factorization 5304641) ∧ 3 ≤ S.card) ∧
    (17 ∣ padicValNat 2 n → 5441 ^ 2 ∣ n ∧ Even (n.factorization 5441)) := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have toSq : ∀ q, q ∈ S → q ^ 2 ∣ n := fun q hq => ((hS q).mp hq).2.2
  have h65537S : 65537 ∈ S := (hS 65537).mpr ⟨prime_65537, by norm_num, h65537⟩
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
  have force_of_S2 : ∀ (p q r : ℕ), p.Prime → p ≠ 2 → p ∣ 2 ^ padicValNat 2 n + 1 →
      q.Prime → q ≠ 2 → q < 2100 → r ∈ P → p ≠ r → q ∣ p + 1 → q ∣ r + 1 → p ∈ S := by
    intro p q r hp hp2 hpd hq hq2 hqlt hrP hne hqp hqr
    by_contra hpS
    have hpP := S5 p hp hp2 hpS hpd
    have := S2 q hq hq2 (big_notMem hNb hqlt) p hpP r hrP hqp hqr
    exact hne this
  have hkb_dvd_2n : (65537 ^ n.factorization 65537 + 1) * (19 + 1) ∣ 2 * n :=
    kernel_component_dvd_2n h hS h2 h65537S (by norm_num) (by norm_num) h19 (big_notMem hNb (by norm_num))
  have dvd_n_of_e : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 65537 ^ n.factorization 65537 + 1 → q ∣ n := by
    intro q hq hq2 hqd
    have hq2n : q ∣ 2 * n := (hqd.trans (dvd_mul_right _ _)).trans hkb_dvd_2n
    exact (hq.dvd_mul.mp hq2n).resolve_left (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
  have he_even : Even (n.factorization 65537) :=
    (hres S subset_rfl hNS hadm2).2 65537 h65537S (by norm_num)
  have he4 : n.factorization 65537 % 4 ≠ 2 := by
    intro hmod
    have h5e : 5 ∣ 65537 ^ n.factorization 65537 + 1 :=
      dvd_base_of_mod (b := 65537) (c := 2) hmod (by norm_num)
    have h25 : 25 ∣ 2 * n := (mul_dvd_mul h5e (by norm_num : 5 ∣ 19 + 1)).trans hkb_dvd_2n
    have h25n : 5 ^ 2 ∣ n := (by decide : Nat.Coprime (5 ^ 2) 2).dvd_of_dvd_mul_left h25
    have h5S : 5 ∈ S := (hS 5).mpr ⟨by norm_num, by norm_num, h25n⟩
    exact absurd (hadm1 5 h5S).1 (by norm_num)
  have he8 : n.factorization 65537 % 8 ≠ 4 := fun hmod =>
    not_dvd 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_n_of_e 17 (by norm_num) (by norm_num)
        (dvd_base_of_mod (b := 65537) (c := 4) hmod dvd_17_65537_4))
  have he16 : n.factorization 65537 % 16 ≠ 8 := fun hmod =>
    not_dvd 257 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_n_of_e 257 (by norm_num) (by norm_num)
        (dvd_base_of_mod (b := 65537) (c := 8) hmod dvd_257_65537_8))
  have he64 : n.factorization 65537 % 64 ≠ 32 := fun hmod =>
    not_dvd 1409 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_n_of_e 1409 (by norm_num) (by norm_num)
        (dvd_base_of_mod (b := 65537) (c := 32) hmod dvd_1409_65537_32))
  have he128 : n.factorization 65537 % 128 ≠ 64 := fun hmod =>
    not_dvd 641 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_n_of_e 641 (by norm_num) (by norm_num)
        (dvd_base_of_mod (b := 65537) (c := 64) hmod dvd_641_65537_64))
  obtain ⟨he16d, he_cases⟩ := e_classify he_even he4 he8 he16 he64 he128
  have hnot3 : ¬ 3 ∣ padicValNat 2 n := by
    intro h3a
    have h193d : 193 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_odd_mul_16 (q := 3) h16 (by norm_num) h3a (dvd_pow_add_one_zmod (by reduce_mod_char))
    have h193P := S5 193 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) h193d
    exact not_dvd 193 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((hmem 193).mp h193P).2.2.1
  have hnot7 : ¬ 7 ∣ padicValNat 2 n := by
    intro h7a
    have h449d : 449 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_odd_mul_16 (q := 7) h16 (by norm_num) h7a (dvd_pow_add_one_zmod (by reduce_mod_char))
    have h449P := S5 449 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) h449d
    exact not_dvd 449 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((hmem 449).mp h449P).2.2.1
  refine ⟨hnot3, hnot7, he16d, he_cases, ?_, ?_, ?_⟩
  · intro h5a
    have hd : 414721 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_odd_mul_16 (q := 5) h16 (by norm_num) h5a (dvd_pow_add_one_zmod (by reduce_mod_char))
    have hS' : 414721 ∈ S :=
      force_of_bad 414721 11 prime_414721 (by norm_num) hd
        (by norm_num) (by norm_num) (by norm_num)
        (not_dvd 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by norm_num)
    exact ⟨toSq _ hS', card_ge_three_of_two h65537S hS' (by norm_num) hthick (by norm_num)⟩
  · intro h11a
    have hd : 5304641 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_odd_mul_16 (q := 11) h16 (by norm_num) h11a (dvd_pow_add_one_zmod (by reduce_mod_char))
    have hS' : 5304641 ∈ S :=
      force_of_S2 5304641 3 5 prime_5304641 (by norm_num) hd
        (by norm_num) (by norm_num) (by norm_num) m5 (by norm_num) (by norm_num) (by norm_num)
    exact ⟨toSq _ hS', (hres S subset_rfl hNS hadm2).2 5304641 hS' (by norm_num),
      card_ge_three_of_two h65537S hS' (by norm_num) hthick (by norm_num)⟩
  · intro h17a
    have hd : 5441 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_odd_mul_16 (q := 17) h16 (by norm_num) h17a (dvd_pow_add_one_zmod (by reduce_mod_char))
    have hS' : 5441 ∈ S :=
      force_of_bad 5441 907 (by norm_num) (by norm_num) hd
        (by norm_num) (by norm_num) (by norm_num)
        (not_dvd 907 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (by norm_num)
    exact ⟨toSq _ hS', (hres S subset_rfl hNS hadm2).2 5441 hS' (by norm_num)⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), fun n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
    h223 h991 h1783 h48 hk hc h32 h65537 => ?_⟩
  obtain ⟨hnot3, hnot7, he16, hec, h5a, h11a, h17a⟩ :=
    f4_structure h hS hadm1 hadm2 h5 h19 hres hl h48 hk h32 h65537
  by_cases h5d : 5 ∣ padicValNat 2 n
  · obtain ⟨h414, hc3⟩ := h5a h5d
    exact (hA1 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
      h223 h991 h1783 h48 hk hc h32 h65537 hnot3 hnot7 he16 hec h5d h414 hc3).trans (le_max_left _ _)
  · by_cases h11d : 11 ∣ padicValNat 2 n
    · obtain ⟨h530, h530e, hc3⟩ := h11a h11d
      exact (hA2 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
        h223 h991 h1783 h48 hk hc h32 h65537 hnot3 hnot7 he16 hec h5d h11d h530 h530e hc3).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hA3 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
        h223 h991 h1783 h48 hk hc h32 h65537 hnot3 hnot7 he16 hec h5d h11d h17a).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2
