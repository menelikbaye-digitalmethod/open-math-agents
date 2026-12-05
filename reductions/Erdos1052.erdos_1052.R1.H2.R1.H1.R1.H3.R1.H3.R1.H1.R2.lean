import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2
-- Complementary split of step H1 (3 simple, a even, q = 2 mod 3 simple):
-- proves unconditional infinite QR+LTE kernel forcing on a (primes r = 3, 5 mod 8 and
-- r = 35, 53 mod 72), proves @MechaNuggan's (#202719) LTE exclusion q | 2^a + 1 -> ¬ q | a,
-- and splits a into 4 sharp 2-adic branches with parity-forced kernel primes (5, 17, 257, 641).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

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
      (5 = q ∨ 5 ∈ S) ∧ (n.primeFactors.card % 2 = 0 → 5 ∈ S)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 4 = 2 →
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
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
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
      (257 = q ∨ 257 ∈ S) ∧ (n.primeFactors.card % 2 = 0 → 257 ∈ S)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 16 = 8 →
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
      (padicValNat 2 n % 64 = 32 → 641 = q ∨ 641 ∈ S) ∧
      (padicValNat 2 n % 64 = 32 → n.primeFactors.card % 2 = 1 → 641 ∈ S)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    16 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

theorem dvd_one_add_pow_zmod {b p d : ℕ} (h : 1 + (b : ZMod p) ^ d = 0) : p ∣ 1 + b ^ d := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h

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

theorem sq_dvd_seed_of_dvd_exp {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hseed : q ∣ 2 ^ a + 1) (hqa : q ∣ a) : q ^ 2 ∣ 1 + 2 ^ a := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨t, rfl⟩ := hqa
  have h1 : ((2 ^ t : ℕ) : ZMod q) ^ q = ((2 ^ t : ℕ) : ZMod q) := ZMod.pow_card _
  have h0 : ((2 ^ (q * t) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hseed
  have hqt : ((2 ^ t : ℕ) : ZMod q) + 1 = 0 := by
    have h2 : ((2 ^ (q * t) : ℕ) : ZMod q) = ((2 ^ t : ℕ) : ZMod q) ^ q := by
      rw [mul_comm, pow_mul]; push_cast; rfl
    rw [Nat.cast_add, Nat.cast_one, h2, h1] at h0
    exact h0
  have htd : q ∣ 1 + 2 ^ t := by
    apply dvd_one_add_pow_zmod
    push_cast at hqt ⊢
    linear_combination hqt
  exact sq_dvd_one_add_pow_mul hq hq2 htd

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  refine ⟨max (max A1 A2) (max A3 A4), fun n hn S hS hcard hna h3 h2a hq_ex hsrc => ?_⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2n : 2 ∣ n := two_dvd_of_isUnitaryPerfect hn
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨q, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, h17, h65537, hpar⟩ := hq_ex
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqpf
  have hq2 : q ≠ 2 := by
    rintro rfl
    rw [h2fac] at hqe1
    omega
  have hq_not_dvd_a : q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n := by
    intro hseed hqa
    have hsq1 : q ^ 2 ∣ 1 + 2 ^ n.factorization 2 := by
      rw [h2fac]; exact sq_dvd_seed_of_dvd_exp hqp hq2 hseed hqa
    have hsqn : q ^ 2 ∣ n := dvd_sq_of_dvd_two_mul hqp hq2 (dvd_two_mul_of_src hn h2pf hsq1)
    have hge : 2 ≤ n.factorization q := (hqp.pow_dvd_iff_le_factorization hn0).mp hsqn
    omega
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
  have hqr72 : ∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S := by
    intro r hr hr72 hmod
    have hr8 : r % 8 = 3 ∨ r % 8 = 5 := by omega
    have hr3 : r % 3 = 2 := by omega
    have hr9 : r % 9 = 8 := by omega
    have h2d : 2 * ((r - 1) / 2) = r - 1 := by rcases hr72 with h | h <;> omega
    have hmod' : padicValNat 2 n % (2 * ((r - 1) / 2)) = (r - 1) / 2 := by rwa [h2d]
    have hdvd : r ∣ 2 ^ padicValNat 2 n + 1 := by
      have h1 := (qr_two_dvd hr hr8).trans (one_add_pow_dvd_of_odd_mul hmod')
      rwa [Nat.add_comm] at h1
    rcases hcall r hr hr3 hdvd with rfl | hrS
    · omega
    · exact hrS
  by_cases ha4 : padicValNat 2 n % 4 = 2
  · have h5d : 5 ∣ 2 ^ padicValNat 2 n + 1 := by
      have h1 := (by norm_num : 5 ∣ 1 + 2 ^ 2).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) ha4)
      rwa [Nat.add_comm] at h1
    have h5or : 5 = q ∨ 5 ∈ S := hcall 5 (by norm_num) (by norm_num) h5d
    have h5par : n.primeFactors.card % 2 = 0 → 5 ∈ S := fun hev => by
      have hqmod := hpar.mp hev
      rw [hqe1, pow_one] at hqmod
      rcases h5or with rfl | h5S
      · omega
      · exact h5S
    exact (hA1 n hn S hS hcard hna h3 h2a
      ⟨q, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, h17, h65537, hpar, hq_not_dvd_a, h5or, h5par⟩
      hsrc hqr2 hqr72 ha4).trans ((le_max_left _ _).trans (le_max_left _ _))
  · have hm4 : padicValNat 2 n % 4 = 0 := mod_double_zero rfl h2a ha4
    by_cases ha8 : padicValNat 2 n % 8 = 4
    · exact (hA2 n hn S hS hcard hna h3 h2a
        ⟨q, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, h17, h65537, hpar, hq_not_dvd_a⟩
        hsrc hqr2 hqr72 ha8 (h17 ha8)).trans ((le_max_right _ _).trans (le_max_left _ _))
    · have hm8 : padicValNat 2 n % 8 = 0 := mod_double_zero rfl hm4 ha8
      by_cases ha16 : padicValNat 2 n % 16 = 8
      · have h257d : 257 ∣ 2 ^ padicValNat 2 n + 1 := by
          have h1 := (by norm_num : 257 ∣ 1 + 2 ^ 8).trans (one_add_pow_dvd_of_odd_mul (e0 := 8) ha16)
          rwa [Nat.add_comm] at h1
        have h257or : 257 = q ∨ 257 ∈ S := hcall 257 (by norm_num) (by norm_num) h257d
        have h257par : n.primeFactors.card % 2 = 0 → 257 ∈ S := fun hev => by
          have hqmod := hpar.mp hev
          rw [hqe1, pow_one] at hqmod
          rcases h257or with rfl | h257S
          · omega
          · exact h257S
        exact (hA3 n hn S hS hcard hna h3 h2a
          ⟨q, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, h17, h65537, hpar, hq_not_dvd_a, h257or, h257par⟩
          hsrc hqr2 hqr72 ha16).trans ((le_max_left _ _).trans (le_max_right _ _))
      · have hm16 : padicValNat 2 n % 16 = 0 := mod_double_zero rfl hm8 ha16
        have hd16 : 16 ∣ padicValNat 2 n := Nat.dvd_of_mod_eq_zero hm16
        have h641or : padicValNat 2 n % 64 = 32 → 641 = q ∨ 641 ∈ S := fun ha64 => by
          have h641d : 641 ∣ 2 ^ padicValNat 2 n + 1 := by
            have h1 := (by norm_num : 641 ∣ 1 + 2 ^ 32).trans (one_add_pow_dvd_of_odd_mul (e0 := 32) ha64)
            rwa [Nat.add_comm] at h1
          exact hcall 641 (by norm_num) (by norm_num) h641d
        have h641par : padicValNat 2 n % 64 = 32 → n.primeFactors.card % 2 = 1 → 641 ∈ S := fun ha64 hodd => by
          have hnot : ¬ (1 + q ^ n.factorization q) % 9 = 3 := fun heq => by
            have := hpar.mpr heq; omega
          rw [hqe1, pow_one] at hnot
          rcases h641or ha64 with rfl | h641S
          · omega
          · exact h641S
        exact (hA4 n hn S hS hcard hna h3 h2a
          ⟨q, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, h17, h65537, hpar, hq_not_dvd_a, h641or, h641par⟩
          hsrc hqr2 hqr72 hd16).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2
