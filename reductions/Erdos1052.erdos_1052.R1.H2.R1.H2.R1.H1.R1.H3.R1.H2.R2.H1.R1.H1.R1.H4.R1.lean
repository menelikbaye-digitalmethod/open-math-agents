import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1

/-!
Extend the modular-order classification of repeated binary prime factors `r ≡ 1 (mod 64)`
from `[4673, 6000)` to `[6000, 14600)` (`k = 94..228` for `r = 64 * k + 1`):
- 31 primes in `[6000, 14600)` are ruled out unconditionally by odd-power certificates,
  half-power `-1` certificates, or forced prime factors `3` / `7` of `padicValNat 2 n`.
- Only `6977` (`109 ∣ a`), `7873` (`41 ∣ a`), and `12161` (`95 ∣ a`) survive below `14600`,
  lifting the remaining range floor in `H4` to `14600 ≤ r`.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H1.R1.H1.R1.H4.R1
-- Credit: @konradber11-png

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H4_R1

private theorem root_power {p a : ℕ} (root : p ∣ 2^a+1) :
    (2 : ZMod p)^a = -1 := by
  have zero := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr root
  push_cast at zero
  exact eq_neg_of_add_eq_zero_left zero

private theorem two_nonzero {p : ℕ} (large : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro zero
  have divides : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using zero)
  exact (not_le_of_gt large) (Nat.le_of_dvd (by decide) divides)

private theorem neg_one_different {p : ℕ} (large : 2 < p) : (-1 : ZMod p) ≠ 1 := by
  intro equal
  apply two_nonzero large
  linear_combination -equal

private theorem excludes_root_of_odd_power {p a t : ℕ} (large : 2 < p) (phase : a % 32 = 16)
    (oddT : Odd t) (fixed : (2 : ZMod p)^(16*t) = 1) : ¬ p ∣ 2^a+1 := by
  intro root
  have split : a = 16 * (a/16) := by omega
  have product : a * t = (16*t) * (a/16) := by
    calc
      _ = (16 * (a/16)) * t := congrArg (· * t) split
      _ = (16*t) * (a/16) := by ac_rfl
  have left : (2 : ZMod p)^(a*t) = -1 := by
    rw [pow_mul, root_power root, oddT.neg_one_pow]
  have right : (2 : ZMod p)^((16*t)*(a/16)) = 1 := by rw [pow_mul, fixed, one_pow]
  exact neg_one_different large (left.symm.trans (product ▸ right))

private theorem half_power_eq_one {p a : ℕ} (phase : a % 32 = 16) (root : p ∣ 2^a+1) :
    ((2 : ZMod p)^32)^(a/16) = 1 := by
  have split : 32 * (a/16) = a * 2 := by omega
  rw [← pow_mul, split, pow_mul, root_power root]
  norm_num

private theorem excludes_root_of_half_power_neg {p a t : ℕ}
    (large : 2 < p) (phase : a % 32 = 16) (negative : ((2 : ZMod p)^32)^t = -1) :
    ¬ p ∣ 2^a+1 := by
  intro root
  have oddK : Odd (a/16) := ⟨a/32, by omega⟩
  let g : ZMod p := (2 : ZMod p)^32
  have left : g^(t*(a/16)) = -1 := by rw [pow_mul, negative, oddK.neg_one_pow]
  have right : g^(t*(a/16)) = 1 := by
    rw [mul_comm, pow_mul, half_power_eq_one phase root, one_pow]
  exact neg_one_different large (left.symm.trans right)

private theorem half_order_divides_exponent {p a d : ℕ} (phase : a % 32 = 16)
    (root : p ∣ 2^a+1) (order : orderOf ((2 : ZMod p)^32) = d) : d ∣ a := by
  have quotient := orderOf_dvd_of_pow_eq_one (half_power_eq_one phase root)
  rw [order] at quotient
  exact quotient.trans (show a/16 ∣ a from ⟨16, by omega⟩)

private theorem prime_dvd_of_pow32_order {p a m M q : ℕ} (phase : a % 32 = 16)
    (hM : M = 32 * m) (root : p ∣ 2^a+1) (order : orderOf ((2 : ZMod p)^M) = q) : q ∣ a := by
  have hexp : M * (a/16) = (32 * (a/16)) * m := by rw [hM, Nat.mul_right_comm]
  have hpow : ((2 : ZMod p)^M)^(a/16) = 1 := by
    rw [← pow_mul, hexp, pow_mul (2 : ZMod p) (32 * (a/16)) m,
      pow_mul (2 : ZMod p) 32 (a/16), half_power_eq_one phase root, one_pow]
  have quotient := orderOf_dvd_of_pow_eq_one hpow
  rw [order] at quotient
  exact quotient.trans (show a/16 ∣ a from ⟨16, by omega⟩)

theorem medium_root_classes {p a : ℕ} (prime : p.Prime) (large : 6000 ≤ p) (small : p < 14600)
    (phase : a % 32 = 16) (noThree : ¬ 3 ∣ a) (noSeven : ¬ 7 ∣ a)
    (root : p ∣ 2^a+1) (multiple : 64 ∣ p-1) :
    (p = 6977 ∧ 109 ∣ a) ∨ (p = 7873 ∧ 41 ∣ a) ∨ (p = 12161 ∧ 95 ∣ a) := by
  obtain ⟨k, hk⟩ := multiple
  have low : 94 ≤ k := by omega
  have high : k ≤ 228 := by omega
  have eq : p = 64 * k + 1 := by omega
  subst p
  interval_cases k
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · refine (noThree (prime_dvd_of_pow32_order (p := 6337) (m := 3) (M := 96) (q := 3)
        phase (by decide) root ?_)).elim
    let _ : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    exact orderOf_eq_prime (by reduce_mod_char) (by reduce_mod_char; decide)
  · norm_num at prime
  · norm_num at prime
  · exact (excludes_root_of_odd_power (p := 6529) (t := 51) (by decide) phase (by decide)
      (by reduce_mod_char) root).elim
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · left
    refine ⟨rfl, half_order_divides_exponent phase root ?_⟩
    let _ : Fact (Nat.Prime 109) := ⟨by norm_num⟩
    exact orderOf_eq_prime (by reduce_mod_char) (by reduce_mod_char; decide)
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · exact (excludes_root_of_half_power_neg (p := 7297) (t := 57) (by decide) phase
      (by reduce_mod_char) root).elim
  · norm_num at prime
  · norm_num at prime
  · exact (excludes_root_of_odd_power (p := 7489) (t := 117) (by decide) phase (by decide)
      (by reduce_mod_char) root).elim
  · norm_num at prime
  · norm_num at prime
  · exact (excludes_root_of_half_power_neg (p := 7681) (t := 60) (by decide) phase
      (by reduce_mod_char) root).elim
  · norm_num at prime
  · norm_num at prime
  · right; left
    refine ⟨rfl, half_order_divides_exponent phase root ?_⟩
    let _ : Fact (Nat.Prime 41) := ⟨by norm_num⟩
    exact orderOf_eq_prime (by reduce_mod_char) (by reduce_mod_char; decide)
  · exact (excludes_root_of_half_power_neg (p := 7937) (t := 62) (by decide) phase
      (by reduce_mod_char) root).elim
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · refine (noSeven (prime_dvd_of_pow32_order (p := 8513) (m := 19) (M := 608) (q := 7)
        phase (by decide) root ?_)).elim
    let _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    exact orderOf_eq_prime (by reduce_mod_char) (by reduce_mod_char; decide)
  · norm_num at prime
  · refine (noThree (prime_dvd_of_pow32_order (p := 8641) (m := 45) (M := 1440) (q := 3)
        phase (by decide) root ?_)).elim
    let _ : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    exact orderOf_eq_prime (by reduce_mod_char) (by reduce_mod_char; decide)
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · exact (excludes_root_of_odd_power (p := 9281) (t := 145) (by decide) phase (by decide)
      (by reduce_mod_char) root).elim
  · norm_num at prime
  · norm_num at prime
  · exact (excludes_root_of_half_power_neg (p := 9473) (t := 37) (by decide) phase
      (by reduce_mod_char) root).elim
  · norm_num at prime
  · refine (noThree (prime_dvd_of_pow32_order (p := 9601) (m := 25) (M := 800) (q := 3)
        phase (by decide) root ?_)).elim
    let _ : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    exact orderOf_eq_prime (by reduce_mod_char) (by reduce_mod_char; decide)
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · exact (excludes_root_of_half_power_neg (p := 9857) (t := 77) (by decide) phase
      (by reduce_mod_char) root).elim
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · exact (excludes_root_of_odd_power (p := 10177) (t := 159) (by decide) phase (by decide)
      (by reduce_mod_char) root).elim
  · norm_num at prime
  · norm_num at prime
  · exact (excludes_root_of_odd_power (p := 10369) (t := 81) (by decide) phase (by decide)
      (by reduce_mod_char) root).elim
  · exact (excludes_root_of_odd_power (p := 10433) (t := 163) (by decide) phase (by decide)
      (by reduce_mod_char) root).elim
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · exact (excludes_root_of_half_power_neg (p := 10753) (t := 28) (by decide) phase
      (by reduce_mod_char) root).elim
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · exact (excludes_root_of_odd_power (p := 11329) (t := 59) (by decide) phase (by decide)
      (by reduce_mod_char) root).elim
  · exact (excludes_root_of_half_power_neg (p := 11393) (t := 89) (by decide) phase
      (by reduce_mod_char) root).elim
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · exact (excludes_root_of_half_power_neg (p := 11777) (t := 46) (by decide) phase
      (by reduce_mod_char) root).elim
  · norm_num at prime
  · norm_num at prime
  · exact (excludes_root_of_odd_power (p := 11969) (t := 187) (by decide) phase (by decide)
      (by reduce_mod_char) root).elim
  · norm_num at prime
  · refine (noThree (prime_dvd_of_pow32_order (p := 12097) (m := 63) (M := 2016) (q := 3)
        phase (by decide) root ?_)).elim
    let _ : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    exact orderOf_eq_prime (by reduce_mod_char) (by reduce_mod_char; decide)
  · right; right
    have h5a : 5 ∣ a := by
      refine prime_dvd_of_pow32_order (p := 12161) (m := 19) (M := 608) (q := 5)
        phase (by decide) root ?_
      let _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      exact orderOf_eq_prime (by reduce_mod_char) (by reduce_mod_char; decide)
    have h19a : 19 ∣ a := by
      refine prime_dvd_of_pow32_order (p := 12161) (m := 5) (M := 160) (q := 19)
        phase (by decide) root ?_
      let _ : Fact (Nat.Prime 19) := ⟨by norm_num⟩
      exact orderOf_eq_prime (by reduce_mod_char) (by reduce_mod_char; decide)
    exact ⟨rfl, (show Nat.Coprime 5 19 by decide).mul_dvd_of_dvd_of_dvd h5a h19a⟩
  · norm_num at prime
  · exact (excludes_root_of_half_power_neg (p := 12289) (t := 96) (by decide) phase
      (by reduce_mod_char) root).elim
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · exact (excludes_root_of_odd_power (p := 13121) (t := 41) (by decide) phase (by decide)
      (by reduce_mod_char) root).elim
  · norm_num at prime
  · refine (noThree (prime_dvd_of_pow32_order (p := 13249) (m := 69) (M := 2208) (q := 3)
        phase (by decide) root ?_)).elim
    let _ : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    exact orderOf_eq_prime (by reduce_mod_char) (by reduce_mod_char; decide)
  · exact (excludes_root_of_half_power_neg (p := 13313) (t := 104) (by decide) phase
      (by reduce_mod_char) root).elim
  · norm_num at prime
  · exact (excludes_root_of_odd_power (p := 13441) (t := 105) (by decide) phase (by decide)
      (by reduce_mod_char) root).elim
  · norm_num at prime
  · norm_num at prime
  · exact (excludes_root_of_odd_power (p := 13633) (t := 213) (by decide) phase (by decide)
      (by reduce_mod_char) root).elim
  · exact (excludes_root_of_half_power_neg (p := 13697) (t := 107) (by decide) phase
      (by reduce_mod_char) root).elim
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · exact (excludes_root_of_half_power_neg (p := 14081) (t := 110) (by decide) phase
      (by reduce_mod_char) root).elim
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · exact (excludes_root_of_odd_power (p := 14401) (t := 225) (by decide) phase (by decide)
      (by reduce_mod_char) root).elim
  · norm_num at prime
  · norm_num at prime
  · exact (excludes_root_of_half_power_neg (p := 14593) (t := 19) (by decide) phase
      (by reduce_mod_char) root).elim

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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 80 ≤ padicValNat 2 n →
    6977 ∈ S → 6977 ∣ 2 ^ padicValNat 2 n + 1 → 109 ∣ padicValNat 2 n →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 80 ≤ padicValNat 2 n →
    7873 ∈ S → 7873 ∣ 2 ^ padicValNat 2 n + 1 → 41 ∣ padicValNat 2 n →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 80 ≤ padicValNat 2 n →
    12161 ∈ S → 12161 ∣ 2 ^ padicValNat 2 n + 1 → 95 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

def H4 : Prop :=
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 80 ≤ padicValNat 2 n →
    (∃ r ∈ S, r ≠ 65537 ∧ 14600 ≤ r ∧ r < 2000000 ∧
      r ∣ 2 ^ padicValNat 2 n + 1 ∧ 64 ∣ r - 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1.H4 := by
  rintro ⟨A₁, bound₁⟩ ⟨A₂, bound₂⟩ ⟨A₃, bound₃⟩ ⟨A₄, bound₄⟩
  refine ⟨max A₁ (max A₂ (max A₃ A₄)), ?_⟩
  intro n hn nonsquare S hS size budget h4 h3 h5 h7 h19 parity h16 not32 h31 smallPrimes
    h607 h223 h3967 h48 thick cardLow cardHigh phase fermatSq not3 not7 h80 witness
  obtain ⟨r, member, notFermat, lower6000, upper, root, multiple⟩ := witness
  have prime := ((hS r).mp member).1
  by_cases lower : 14600 ≤ r
  · exact (bound₄ n hn nonsquare S hS size budget h4 h3 h5 h7 h19 parity h16 not32 h31 smallPrimes
      h607 h223 h3967 h48 thick cardLow cardHigh phase fermatSq not3 not7 h80
      ⟨r, member, notFermat, lower, upper, root, multiple⟩).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  rcases medium_root_classes prime lower6000 (lt_of_not_ge lower) phase not3 not7 root multiple with h | h | h
  · obtain ⟨rfl, divides⟩ := h
    exact (bound₁ n hn nonsquare S hS size budget h4 h3 h5 h7 h19 parity h16 not32 h31 smallPrimes
      h607 h223 h3967 h48 thick cardLow cardHigh phase fermatSq not3 not7 h80
      member root divides).trans (le_max_left _ _)
  · obtain ⟨rfl, divides⟩ := h
    exact (bound₂ n hn nonsquare S hS size budget h4 h3 h5 h7 h19 parity h16 not32 h31 smallPrimes
      h607 h223 h3967 h48 thick cardLow cardHigh phase fermatSq not3 not7 h80
      member root divides).trans ((le_max_left _ _).trans (le_max_right _ _))
  · obtain ⟨rfl, divides⟩ := h
    exact (bound₃ n hn nonsquare S hS size budget h4 h3 h5 h7 h19 parity h16 not32 h31 smallPrimes
      h607 h223 h3967 h48 thick cardLow cardHigh phase fermatSq not3 not7 h80
      member root divides).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H4_R1
