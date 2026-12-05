import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R3

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R3.H3.R1 of step
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R3.H3.

Setting: n unitary perfect, a = padicValNat 2 n, S the set of repeated odd primes of n,
3 and 5 do not divide n, 17 is in S, 4 divides a and e(17), 236 <= a.

Proved here and added to every hypothesis (the 5-ledger; 5 never divides a factor 1 + q^e(q)):
  * even_of_mod5_four: a prime q = 4 mod 5 of n has an even exponent.  So every simple odd prime
    of n is 1, 7 or 13 mod 15, and every prime of n that is 4 mod 5 is repeated.
  * ne_two_of_mod5: a prime q = 2 or 3 mod 5 of n has exponent not 2 mod 4.
  * fermat_mem: a = 8 mod 16 puts 257 in S and a = 16 mod 32 puts 65537 in S (the parent
    dropped these two clauses in this case).

Four-way split on the exponent of 17, each case with its forced primes:
  * H1: e(17) = 4 mod 8 and 41761 = (17^4 + 1) / 2 is repeated.
  * H2: e(17) = 4 mod 8 and 41761 is simple.  Then 41762 = 2 * 7 * 19 * 157 gives 7, 19, 157 | n;
    19 = 4 mod 5 is repeated; 157 is repeated or else 158 = 2 * 79 gives 79 | n and
    79 = 4 mod 5 is repeated; e(19) = 2 mod 4 gives 181 | n.
  * In H1 and H2: e(17) = 12 mod 24 gives 73, 1321, 72337 | n (17^12 + 1).
  * H3: e(17) = 8 mod 16.  Then 17^8 + 1 = 2 * 18913 * 184417 gives both primes;
    184417 simple gives 13 | n and 41, 173 in S; 18913 simple gives 7, 193 | n.
  * H4: 16 | e(17), so 16 <= e(17); e(17) = 16 mod 32 gives 257 and 1801601 in S
    (17^16 + 1 = 2 * 257 * 1801601 * 52548582913).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R3_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos
  cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R3.Erdos1052H4R3 (factor_dvd_n
  mem_S_of_mod3_two)

/-- With 5 not dividing n, a prime factor q = 4 mod 5 of n has an even exponent:
otherwise 5 divides 1 + q, which divides 1 + q^e(q), which divides 2n. -/
theorem even_of_mod5_four {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hn5 : ¬ 5 ∣ n) :
    ∀ q ∈ n.primeFactors, q % 5 = 4 → n.factorization q % 2 = 0 := by
  intro q hq hq5
  by_contra hodd
  have hmod : n.factorization q % (2 * 1) = 1 := by omega
  have hd : 5 ∣ 1 + q ^ 1 := by rw [pow_one]; omega
  exact hn5 (factor_dvd_n h (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
    (by norm_num) (by decide) hmod hd)

/-- With 5 not dividing n, a prime factor q = 2 or 3 mod 5 of n has exponent not 2 mod 4:
otherwise 5 divides 1 + q^2, which divides 1 + q^e(q), which divides 2n. -/
theorem ne_two_of_mod5 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hn5 : ¬ 5 ∣ n) :
    ∀ q ∈ n.primeFactors, q % 5 = 2 ∨ q % 5 = 3 → n.factorization q % 4 ≠ 2 := by
  intro q hq hq5 hm
  have hsq : q ^ 2 % 5 = 4 := by
    have hpm := Nat.pow_mod q 2 5
    rcases hq5 with h2 | h3
    · rw [h2] at hpm; exact hpm.trans (by norm_num)
    · rw [h3] at hpm; exact hpm.trans (by norm_num)
  have hd : 5 ∣ 1 + q ^ 2 := by omega
  exact hn5 (factor_dvd_n (d := 2) h (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq) (by norm_num) (by decide) hm hd)

/-- An odd prime q dividing p + 1 for a simple prime p of n divides n. -/
theorem simple_dvd {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors)
    (hs : n.factorization p = 1) (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 1 + p) : q ∣ n := by
  refine dvd_of_dvd_two_mul (cop2 hq hq2) (dvd_two_mul_of_src h hp ?_)
  rwa [hs, pow_one]

theorem mem_S_of_two_le {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hqp : q.Prime) (hq2 : q ≠ 2)
    (h2 : 2 ≤ n.factorization q) : q ∈ S :=
  (hS q).mpr ⟨hqp, hq2, (hqp.pow_dvd_iff_le_factorization hn).mpr h2⟩

theorem mem_S_of_even {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hqp : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ n)
    (hev : n.factorization q % 2 = 0) : q ∈ S := by
  have hpos := fact_pos (Nat.mem_primeFactors.mpr ⟨hqp, hqn, hn⟩)
  exact mem_S_of_two_le hn hS hqp hq2 (by omega)

theorem prime_65537 : Nat.Prime 65537 := by norm_num

/-- The Fermat primes 257 and 65537 are repeated when a = 8 mod 16, resp. a = 16 mod 32. -/
theorem fermat_mem {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq2 : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) :
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) := by
  have h2n : 2 ∣ n := two_dvd_of_isUnitaryPerfect h
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · have hm' : n.factorization 2 % (2 * 8) = 8 := by rw [fact2_eq]; exact hm
    exact mem_S_of_mod3_two h hS hq2 (by norm_num) (by decide) (by decide)
      (factor_dvd_n (d := 8) h Nat.prime_two h2n (by norm_num) (by decide) hm' (by norm_num))
  · have hm' : n.factorization 2 % (2 * 16) = 16 := by rw [fact2_eq]; exact hm
    exact mem_S_of_mod3_two h hS hq2 prime_65537 (by decide) (by decide)
      (factor_dvd_n (d := 16) h Nat.prime_two h2n prime_65537 (by decide) hm' (by norm_num))

theorem mem_S_of_ne_one {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hqp : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ n)
    (hne : ¬ n.factorization q = 1) : q ∈ S := by
  have hpos := fact_pos (Nat.mem_primeFactors.mpr ⟨hqp, hqn, hn⟩)
  exact mem_S_of_two_le hn hS hqp hq2 (by omega)

theorem sixteen_case {e : ℕ} (h4 : 4 ≤ e) (hm : e % 4 = 0) (h8 : ¬ e % 8 = 4)
    (h16 : ¬ e % 16 = 8) : 16 ≤ e ∧ e % 16 = 0 := by omega

theorem prime_41761 : Nat.Prime 41761 := by norm_num
theorem prime_72337 : Nat.Prime 72337 := by norm_num
theorem prime_18913 : Nat.Prime 18913 := by norm_num
theorem prime_184417 : Nat.Prime 184417 := by norm_num
theorem prime_1801601 : Nat.Prime 1801601 := by norm_num

/-- 17^12 + 1 = 2 * 73 * 1321 * 41761 * 72337. -/
theorem e17_mod24 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h17n : 17 ∣ n) :
    n.factorization 17 % 24 = 12 → 73 ∣ n ∧ 1321 ∣ n ∧ 72337 ∣ n := by
  intro hm
  have hp17 : Nat.Prime 17 := by norm_num
  exact ⟨factor_dvd_n (d := 12) h hp17 h17n (by norm_num) (by decide) hm (by norm_num),
    factor_dvd_n (d := 12) h hp17 h17n (by norm_num) (by decide) hm (by norm_num),
    factor_dvd_n (d := 12) h hp17 h17n prime_72337 (by decide) hm (by norm_num)⟩

/-- 41761 simple: 41762 = 2 * 7 * 19 * 157, then the 5-ledger on 19, 157 and 79. -/
theorem simple_41761 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hM1 : ∀ q ∈ n.primeFactors, q % 5 = 4 → n.factorization q % 2 = 0)
    (hd : 41761 ∣ n) (hs : n.factorization 41761 = 1) :
    7 ∣ n ∧ 19 ∈ S ∧ 157 ∣ n ∧ (157 ∈ S ∨ 79 ∈ S) ∧
      (n.factorization 19 % 4 = 2 → 181 ∣ n) := by
  have hn : n ≠ 0 := h.2.ne'
  have hpf : 41761 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_41761, hd, hn⟩
  have h7 : 7 ∣ n := simple_dvd h hpf hs (by norm_num) (by decide) (by norm_num)
  have h19 : 19 ∣ n := simple_dvd h hpf hs (by norm_num) (by decide) (by norm_num)
  have h157 : 157 ∣ n := simple_dvd h hpf hs (by norm_num) (by decide) (by norm_num)
  have hp19 : Nat.Prime 19 := by norm_num
  have hp157 : Nat.Prime 157 := by norm_num
  have hp79 : Nat.Prime 79 := by norm_num
  have h19S : 19 ∈ S := mem_S_of_even hn hS hp19 (by decide) h19
    (hM1 19 (Nat.mem_primeFactors.mpr ⟨hp19, h19, hn⟩) (by decide))
  refine ⟨h7, h19S, h157, ?_, fun hm =>
    factor_dvd_n (d := 2) h hp19 h19 (by norm_num) (by decide) hm (by norm_num)⟩
  by_cases hs157 : n.factorization 157 = 1
  · right
    have h79 : 79 ∣ n := simple_dvd h (Nat.mem_primeFactors.mpr ⟨hp157, h157, hn⟩) hs157 hp79
      (by decide) (by norm_num)
    exact mem_S_of_even hn hS hp79 (by decide) h79
      (hM1 79 (Nat.mem_primeFactors.mpr ⟨hp79, h79, hn⟩) (by decide))
  · left
    exact mem_S_of_ne_one hn hS hp157 (by decide) h157 hs157

/-- 17^8 + 1 = 2 * 18913 * 184417; 184418 = 2 * 13 * 41 * 173; 18914 = 2 * 7^2 * 193. -/
theorem e17_mod16 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq2 : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (h17n : 17 ∣ n) (hm16 : n.factorization 17 % 16 = 8) :
    18913 ∣ n ∧ 184417 ∣ n ∧ (n.factorization 184417 = 1 → 13 ∣ n ∧ 41 ∈ S ∧ 173 ∈ S) ∧
      (n.factorization 18913 = 1 → 7 ∣ n ∧ 193 ∣ n) := by
  have hn : n ≠ 0 := h.2.ne'
  have hp17 : Nat.Prime 17 := by norm_num
  have h1 : 18913 ∣ n :=
    factor_dvd_n (d := 8) h hp17 h17n prime_18913 (by decide) hm16 (by norm_num)
  have h2 : 184417 ∣ n :=
    factor_dvd_n (d := 8) h hp17 h17n prime_184417 (by decide) hm16 (by norm_num)
  refine ⟨h1, h2, fun hs => ?_, fun hs => ?_⟩
  · have hpf : 184417 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_184417, h2, hn⟩
    exact ⟨simple_dvd h hpf hs (by norm_num) (by decide) (by norm_num),
      mem_S_of_mod3_two h hS hq2 (by norm_num) (by decide) (by decide)
        (simple_dvd h hpf hs (by norm_num) (by decide) (by norm_num)),
      mem_S_of_mod3_two h hS hq2 (by norm_num) (by decide) (by decide)
        (simple_dvd h hpf hs (by norm_num) (by decide) (by norm_num))⟩
  · have hpf : 18913 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_18913, h1, hn⟩
    exact ⟨simple_dvd h hpf hs (by norm_num) (by decide) (by norm_num),
      simple_dvd h hpf hs (by norm_num) (by decide) (by norm_num)⟩

/-- 17^16 + 1 = 2 * 257 * 1801601 * 52548582913, and 257, 1801601 are 2 mod 3. -/
theorem e17_mod32 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq2 : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (h17n : 17 ∣ n) :
    n.factorization 17 % 32 = 16 → 257 ∈ S ∧ 1801601 ∈ S := by
  intro hm
  have hp17 : Nat.Prime 17 := by norm_num
  exact ⟨mem_S_of_mod3_two h hS hq2 (by norm_num) (by decide) (by decide)
      (factor_dvd_n (d := 16) h hp17 h17n (by norm_num) (by decide) hm (by norm_num)),
    mem_S_of_mod3_two h hS hq2 prime_1801601 (by decide) (by decide)
      (factor_dvd_n (d := 16) h hp17 h17n prime_1801601 (by decide) hm (by norm_num))⟩

-- H1: e(17) = 4 mod 8 and 41761 = (17^4 + 1) / 2 is a repeated prime of n.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 4 ∣ padicValNat 2 n → 236 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    ¬ 5 ∣ n → 17 ∈ S →
    (∀ q ∈ n.primeFactors, q % 5 = 4 → n.factorization q % 2 = 0) →
    (∀ q ∈ n.primeFactors, q % 5 = 2 ∨ q % 5 = 3 → n.factorization q % 4 ≠ 2) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) → (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    n.factorization 17 % 8 = 4 → 41761 ∈ S →
    (n.factorization 17 % 24 = 12 → 73 ∣ n ∧ 1321 ∣ n ∧ 72337 ∣ n) →
    padicValNat 2 n ≤ A

-- H2: e(17) = 4 mod 8 and 41761 is a simple prime of n; then 7, 19, 157 divide n, 19 is repeated,
-- and 157 or 79 is repeated.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 4 ∣ padicValNat 2 n → 236 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    ¬ 5 ∣ n → 17 ∈ S →
    (∀ q ∈ n.primeFactors, q % 5 = 4 → n.factorization q % 2 = 0) →
    (∀ q ∈ n.primeFactors, q % 5 = 2 ∨ q % 5 = 3 → n.factorization q % 4 ≠ 2) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) → (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    n.factorization 17 % 8 = 4 → n.factorization 41761 = 1 →
    7 ∣ n → 19 ∈ S → 157 ∣ n → (157 ∈ S ∨ 79 ∈ S) →
    (n.factorization 19 % 4 = 2 → 181 ∣ n) →
    (n.factorization 17 % 24 = 12 → 73 ∣ n ∧ 1321 ∣ n ∧ 72337 ∣ n) →
    padicValNat 2 n ≤ A

-- H3: e(17) = 8 mod 16; then 18913 and 184417 (the odd primes of 17^8 + 1) divide n.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 4 ∣ padicValNat 2 n → 236 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    ¬ 5 ∣ n → 17 ∈ S →
    (∀ q ∈ n.primeFactors, q % 5 = 4 → n.factorization q % 2 = 0) →
    (∀ q ∈ n.primeFactors, q % 5 = 2 ∨ q % 5 = 3 → n.factorization q % 4 ≠ 2) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) → (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    n.factorization 17 % 16 = 8 → 18913 ∣ n → 184417 ∣ n →
    (n.factorization 184417 = 1 → 13 ∣ n ∧ 41 ∈ S ∧ 173 ∈ S) →
    (n.factorization 18913 = 1 → 7 ∣ n ∧ 193 ∣ n) →
    padicValNat 2 n ≤ A

-- H4: 16 divides e(17); if e(17) = 16 mod 32 then 257 and 1801601 (primes of 17^16 + 1) are repeated.
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 4 ∣ padicValNat 2 n → 236 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    ¬ 5 ∣ n → 17 ∈ S →
    (∀ q ∈ n.primeFactors, q % 5 = 4 → n.factorization q % 2 = 0) →
    (∀ q ∈ n.primeFactors, q % 5 = 2 ∨ q % 5 = 3 → n.factorization q % 4 ≠ 2) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) → (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    16 ≤ n.factorization 17 → n.factorization 17 % 16 = 0 →
    (n.factorization 17 % 32 = 16 → 257 ∈ S ∧ 1801601 ∈ S) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R3.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4),
    fun n h S hS hc hna h3n h4a h236 hsimp hq2 hz hcard hsrc hn5 h17S h17ge4 h17m0 h41761 => ?_⟩
  have hn : n ≠ 0 := h.2.ne'
  have hM1 := even_of_mod5_four h hn5
  have hM2 := ne_two_of_mod5 h hn5
  obtain ⟨h257, h65537⟩ := fermat_mem h hS hq2
  have h17n : 17 ∣ n := dvd_trans (dvd_pow_self 17 (by decide)) ((hS 17).mp h17S).2.2
  by_cases hm8 : n.factorization 17 % 8 = 4
  · have hd := h41761 hm8
    have h24 := e17_mod24 h h17n
    by_cases hs : n.factorization 41761 = 1
    · obtain ⟨h7, h19S, h157, h157or, h181⟩ := simple_41761 h hS hM1 hd hs
      exact (h2 n h S hS hc hna h3n h4a h236 hsimp hq2 hz hcard hsrc hn5 h17S hM1 hM2 h257 h65537
        hm8 hs h7 h19S h157 h157or h181 h24).trans ((le_max_right _ _).trans (le_max_left _ _))
    · have h41761S : 41761 ∈ S := mem_S_of_ne_one hn hS prime_41761 (by decide) hd hs
      exact (h1 n h S hS hc hna h3n h4a h236 hsimp hq2 hz hcard hsrc hn5 h17S hM1 hM2 h257 h65537
        hm8 h41761S h24).trans ((le_max_left _ _).trans (le_max_left _ _))
  · by_cases hm16 : n.factorization 17 % 16 = 8
    · obtain ⟨h18913, h184417, hA, hB⟩ := e17_mod16 h hS hq2 h17n hm16
      exact (h3 n h S hS hc hna h3n h4a h236 hsimp hq2 hz hcard hsrc hn5 h17S hM1 hM2 h257 h65537
        hm16 h18913 h184417 hA hB).trans ((le_max_left _ _).trans (le_max_right _ _))
    · obtain ⟨h16, hm0⟩ := sixteen_case h17ge4 h17m0 hm8 hm16
      exact (h4 n h S hS hc hna h3n h4a h236 hsimp hq2 hz hcard hsrc hn5 h17S hM1 hM2 h257 h65537
        h16 hm0 (e17_mod32 h hS hq2 h17n)).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R3_H3_R1
