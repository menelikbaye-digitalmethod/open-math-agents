import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1
-- Splits step H1 (¬ 3 | n, a = 4 mod 8, 17 in S, ¬ 17 | a, simple q = 67 mod 102 supplier):
-- proves unconditional infinite QR+LTE kernel forcing on a (r = 3, 5 mod 8 and r = 5, 11 mod 24),
-- odd-multiple forcing for 3, 11, 19, 41 | a (241/11, 353, 1217, 13121),
-- and splits e = n.factorization 17 into 4 sharp 2-adic branches (e % 4 = 2, e % 8 = 4, e % 16 = 8, 16 | e).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (∃ q ∈ n.primeFactors, q % 102 = 67 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 24 = 5 ∨ r % 24 = 11) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    (3 ∣ padicValNat 2 n → 241 ∣ n ∧ (241 ∈ S ∨ 11 ∈ S)) →
    (11 ∣ padicValNat 2 n → 353 ∈ S) →
    (19 ∣ padicValNat 2 n → 1217 ∈ S) →
    (41 ∣ padicValNat 2 n → 13121 ∈ S) →
    n.factorization 17 % 4 = 2 → 5 ∈ S → 29 ∈ S → 3 ≤ S.card →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (∃ q ∈ n.primeFactors, q % 102 = 67 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 24 = 5 ∨ r % 24 = 11) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    (3 ∣ padicValNat 2 n → 241 ∣ n ∧ (241 ∈ S ∨ 11 ∈ S)) →
    (11 ∣ padicValNat 2 n → 353 ∈ S) →
    (19 ∣ padicValNat 2 n → 1217 ∈ S) →
    (41 ∣ padicValNat 2 n → 13121 ∈ S) →
    n.factorization 17 % 8 = 4 → 41761 ∣ n →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (∃ q ∈ n.primeFactors, q % 102 = 67 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 24 = 5 ∨ r % 24 = 11) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    (3 ∣ padicValNat 2 n → 241 ∣ n ∧ (241 ∈ S ∨ 11 ∈ S)) →
    (11 ∣ padicValNat 2 n → 353 ∈ S) →
    (19 ∣ padicValNat 2 n → 1217 ∈ S) →
    (41 ∣ padicValNat 2 n → 13121 ∈ S) →
    n.factorization 17 % 16 = 8 → 18913 ∣ n → 184417 ∣ n →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (∃ q ∈ n.primeFactors, q % 102 = 67 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 24 = 5 ∨ r % 24 = 11) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    (3 ∣ padicValNat 2 n → 241 ∣ n ∧ (241 ∈ S ∨ 11 ∈ S)) →
    (11 ∣ padicValNat 2 n → 353 ∈ S) →
    (19 ∣ padicValNat 2 n → 1217 ∈ S) →
    (41 ∣ padicValNat 2 n → 13121 ∈ S) →
    16 ∣ n.factorization 17 → (n.factorization 17 % 32 = 16 → 257 ∈ S) →
    padicValNat 2 n ≤ A

theorem zmod_sq {p : ℕ} {a b c : ZMod p} {k k2 : ℕ} (hk : 2 * k = k2) (h1 : a ^ k = b) (h2 : b * b = c) :
    a ^ k2 = c := by
  rw [← hk, mul_comm, pow_mul, h1, sq, h2]

theorem dvd_one_add_pow_zmod {b p d : ℕ} (h : 1 + (b : ZMod p) ^ d = 0) : p ∣ 1 + b ^ d := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h

theorem dvd_257_seventeen_16 : 257 ∣ 1 + 17 ^ 16 := by
  have h1 : (17 : ZMod 257) ^ 1 = 17 := by reduce_mod_char
  have h2 : (17 : ZMod 257) ^ 2 = 32 := zmod_sq rfl h1 (by reduce_mod_char)
  have h4 : (17 : ZMod 257) ^ 4 = 253 := zmod_sq rfl h2 (by reduce_mod_char)
  have h8 : (17 : ZMod 257) ^ 8 = 16 := zmod_sq rfl h4 (by reduce_mod_char)
  have h16 : (17 : ZMod 257) ^ 16 = 256 := zmod_sq rfl h8 (by reduce_mod_char)
  exact dvd_one_add_pow_zmod (by change 1 + (17 : ZMod 257) ^ 16 = 0; rw [h16]; reduce_mod_char)

theorem dvd_353_two_44 : 353 ∣ 1 + 2 ^ 44 := dvd_one_add_pow_zmod (by reduce_mod_char)

theorem dvd_1217_two_76 : 1217 ∣ 1 + 2 ^ 76 := dvd_one_add_pow_zmod (by reduce_mod_char)

theorem dvd_13121_two_164 : 13121 ∣ 1 + 2 ^ 164 := dvd_one_add_pow_zmod (by reduce_mod_char)

theorem sq_dvd_one_add_pow_mul {r b d : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ 1 + b ^ d) :
    r ^ 2 ∣ 1 + b ^ (r * d) := by
  have hodd : Odd r := hr.odd_of_ne_two hr2
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  obtain ⟨k, hk⟩ := hd
  rw [← Int.natCast_dvd_natCast]
  push_cast
  have hx : (b : ℤ) ^ d = (r : ℤ) * (k : ℤ) - 1 := by
    have hk' : (1 : ℤ) + (b : ℤ) ^ d = (r : ℤ) * (k : ℤ) := by exact_mod_cast hk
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
  have hcancel : (1 : ℤ) + (-1 + (r : ℤ) * k * (-1) ^ (r - 1) * r +
      ∑ m ∈ Finset.range (r - 1),
        ((r : ℤ) * k) ^ (m + 2) * (-1) ^ (r - (m + 2)) * (r.choose (m + 2) : ℤ)) =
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
    r ∣ 1 + 2 ^ ((r - 1) / 2) := by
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
  have h1 : ((2 : ℕ) : ZMod r) ^ ((r - 1) / 2) = -1 := by
    have hdiv : r / 2 = (r - 1) / 2 := by omega
    rw [hdiv] at hpow
    simpa using hpow.symm
  apply dvd_one_add_pow_zmod
  rw [h1]
  ring

theorem dvd_sq_of_dvd_two_mul {r n : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (h : r ^ 2 ∣ 2 * n) : r ^ 2 ∣ n := by
  have hcop : Nat.Coprime (r ^ 2) 2 := (cop2 hr hr2).pow_left 2
  exact hcop.dvd_of_dvd_mul_left h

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  refine ⟨max (max A1 A2) (max A3 A4),
    fun n hn S hS hcard hna hnot3 h2a h125 hsimp heven hz hpar hsrc ha8 h17 hnot17 hqsup => ?_⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2n : 2 ∣ n := two_dvd_of_isUnitaryPerfect hn
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h17n : 17 ∣ n := (dvd_pow_self 17 (by decide : 2 ≠ 0)).trans ((hS 17).mp h17).2.2
  have h17pf : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h17n, hn0⟩
  have hmemS_of_mod3 : ∀ r : ℕ, r.Prime → r ≠ 2 → r % 3 = 2 → r ∣ n → r ∈ S := by
    intro r hr hr2 hr3 hrn
    have hrpf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩
    have hre := heven r hrpf hr3
    have hpos := hr.factorization_pos_of_dvd hn0 hrn
    have hge2 : 2 ≤ n.factorization r := by omega
    exact (hS r).mpr ⟨hr, hr2, (hr.pow_dvd_iff_le_factorization hn0).mpr hge2⟩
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
      have hmod' : n.factorization 2 % (2 * ((r - 1) / 2)) = (r - 1) / 2 := by rwa [h2d, h2fac]
      have hdvd : r ∣ 1 + 2 ^ n.factorization 2 :=
        (qr_two_dvd hr hrmod).trans (one_add_pow_dvd_of_odd_mul hmod')
      exact dvd_of_dvd_two_mul (cop2 hr hr2) (dvd_two_mul_of_src hn h2pf hdvd)
    · intro hmod
      have hmod' : n.factorization 2 % (2 * (r * ((r - 1) / 2))) = r * ((r - 1) / 2) := by rwa [h2rd, h2fac]
      have hdvd : r ^ 2 ∣ 1 + 2 ^ n.factorization 2 :=
        (sq_dvd_one_add_pow_mul hr hr2 (qr_two_dvd hr hrmod)).trans
          (one_add_pow_dvd_of_odd_mul hmod')
      have hsq : r ^ 2 ∣ n := dvd_sq_of_dvd_two_mul hr hr2 (dvd_two_mul_of_src hn h2pf hdvd)
      exact (hS r).mpr ⟨hr, hr2, hsq⟩
  have hqr24 : ∀ r : ℕ, r.Prime → (r % 24 = 5 ∨ r % 24 = 11) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S := by
    intro r hr hr24 hmod
    have hr8 : r % 8 = 3 ∨ r % 8 = 5 := by omega
    have hr2 : r ≠ 2 := by omega
    have hr3 : r % 3 = 2 := by omega
    exact hmemS_of_mod3 r hr hr2 hr3 ((hqr2 r hr hr8).1 hmod)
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
      have h11src : 11 ∣ 1 + 241 ^ n.factorization 241 := by rw [h241e]; norm_num
      have h11n : 11 ∣ n :=
        dvd_of_dvd_two_mul (cop2 (by norm_num) (by norm_num)) (dvd_two_mul_of_src hn h241pf h11src)
      exact hmemS_of_mod3 11 (by norm_num) (by norm_num) (by norm_num) h11n
  have memS_of_odd_mul4 : ∀ (q p : ℕ), q % 2 = 1 → p.Prime → p ≠ 2 → p % 3 = 2 →
      p ∣ 1 + 2 ^ (4 * q) → q ∣ padicValNat 2 n → p ∈ S := by
    intro q p hqodd hp hp2 hp3 hpd hqd
    have hsrc : p ∣ 1 + 2 ^ n.factorization 2 := by
      rw [h2fac]; exact dvd_odd_mul_4 ha8 hqodd hqd hpd
    exact hmemS_of_mod3 p hp hp2 hp3 (dvd_of_dvd_two_mul (cop2 hp hp2) (dvd_two_mul_of_src hn h2pf hsrc))
  have h11a : 11 ∣ padicValNat 2 n → 353 ∈ S :=
    memS_of_odd_mul4 11 353 (by norm_num) (by norm_num) (by norm_num) (by norm_num) dvd_353_two_44
  have h19a : 19 ∣ padicValNat 2 n → 1217 ∈ S :=
    memS_of_odd_mul4 19 1217 (by norm_num) (by norm_num) (by norm_num) (by norm_num) dvd_1217_two_76
  have h41a : 41 ∣ padicValNat 2 n → 13121 ∈ S :=
    memS_of_odd_mul4 41 13121 (by norm_num) (by norm_num) (by norm_num) (by norm_num) dvd_13121_two_164
  have he17_2 : n.factorization 17 % 2 = 0 := heven 17 h17pf (by norm_num)
  by_cases he4 : n.factorization 17 % 4 = 2
  · have h5n : 5 ∣ n :=
      dvd_of_dvd_two_mul (cop2 (by norm_num) (by norm_num))
        (dvd_two_mul_of_src hn h17pf ((by norm_num : 5 ∣ 1 + 17 ^ 2).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) he4)))
    have h29n : 29 ∣ n :=
      dvd_of_dvd_two_mul (cop2 (by norm_num) (by norm_num))
        (dvd_two_mul_of_src hn h17pf ((by norm_num : 29 ∣ 1 + 17 ^ 2).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) he4)))
    have h5S : 5 ∈ S := hmemS_of_mod3 5 (by norm_num) (by norm_num) (by norm_num) h5n
    have h29S : 29 ∈ S := hmemS_of_mod3 29 (by norm_num) (by norm_num) (by norm_num) h29n
    have hsub : ({5, 17, 29} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc3 : 3 ≤ S.card := by
      have := Finset.card_le_card hsub
      simpa using this
    exact (hA1 n hn S hS hcard hna hnot3 h2a h125 hsimp heven hz hpar hsrc ha8 h17 hnot17 hqsup
      hqr2 hqr24 h3a h11a h19a h41a he4 h5S h29S hc3).trans ((le_max_left _ _).trans (le_max_left _ _))
  · have hm4 : n.factorization 17 % 4 = 0 := mod_double_zero rfl he17_2 he4
    by_cases he8 : n.factorization 17 % 8 = 4
    · have h41761 : 41761 ∣ n :=
        dvd_of_dvd_two_mul (cop2 (by norm_num) (by norm_num))
          (dvd_two_mul_of_src hn h17pf ((by norm_num : 41761 ∣ 1 + 17 ^ 4).trans (one_add_pow_dvd_of_odd_mul (e0 := 4) he8)))
      exact (hA2 n hn S hS hcard hna hnot3 h2a h125 hsimp heven hz hpar hsrc ha8 h17 hnot17 hqsup
        hqr2 hqr24 h3a h11a h19a h41a he8 h41761).trans ((le_max_right _ _).trans (le_max_left _ _))
    · have hm8 : n.factorization 17 % 8 = 0 := mod_double_zero rfl hm4 he8
      by_cases he16 : n.factorization 17 % 16 = 8
      · have h18913 : 18913 ∣ n :=
          dvd_of_dvd_two_mul (cop2 (by norm_num) (by norm_num))
            (dvd_two_mul_of_src hn h17pf ((by norm_num : 18913 ∣ 1 + 17 ^ 8).trans (one_add_pow_dvd_of_odd_mul (e0 := 8) he16)))
        have h184417 : 184417 ∣ n :=
          dvd_of_dvd_two_mul (cop2 (by norm_num) (by norm_num))
            (dvd_two_mul_of_src hn h17pf ((by norm_num : 184417 ∣ 1 + 17 ^ 8).trans (one_add_pow_dvd_of_odd_mul (e0 := 8) he16)))
        exact (hA3 n hn S hS hcard hna hnot3 h2a h125 hsimp heven hz hpar hsrc ha8 h17 hnot17 hqsup
          hqr2 hqr24 h3a h11a h19a h41a he16 h18913 h184417).trans ((le_max_left _ _).trans (le_max_right _ _))
      · have hm16 : n.factorization 17 % 16 = 0 := mod_double_zero rfl hm8 he16
        have hd16 : 16 ∣ n.factorization 17 := Nat.dvd_of_mod_eq_zero hm16
        have h257 : n.factorization 17 % 32 = 16 → 257 ∈ S := fun he32 => by
          have h257n : 257 ∣ n :=
            dvd_of_dvd_two_mul (cop2 (by norm_num) (by norm_num))
              (dvd_two_mul_of_src hn h17pf (dvd_257_seventeen_16.trans (one_add_pow_dvd_of_odd_mul (e0 := 16) he32)))
          exact hmemS_of_mod3 257 (by norm_num) (by norm_num) (by norm_num) h257n
        exact (hA4 n hn S hS hcard hna hnot3 h2a h125 hsimp heven hz hpar hsrc ha8 h17 hnot17 hqsup
          hqr2 hqr24 h3a h11a h19a h41a hd16 h257).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
