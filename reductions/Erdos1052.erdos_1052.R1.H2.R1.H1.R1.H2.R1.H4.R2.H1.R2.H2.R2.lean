import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R2

/-!
# Structural source-allocation reduction for Erdos1052...R2.H1.R2.H2

For a unitary perfect number n whose sole repeated odd prime is 257, with
a = v2(n) = 8 mod 16, a > 8, Even (v257(n)), and the parent 12-class sieve:

1. Sharp Graham master_leaf weight bounds eliminate both (not 5|n and not 11|n)
   and 11|n directly (forcing a <= 9, contradicting 8 < a), proving 5|n, 3|n,
   not 11|n, and p % 3 != 2 for every simple odd prime p != 5. A second
   master_leaf bound proves 7|n.
2. Using 5|n, any odd divisor r = 2 mod 3 coprime to 5 and 257 of 2*n gives a
   second supplier of 3, contradicting unique repetition of 257. This directly
   proves not 257|a, v257(2^a+1) = 1, 1024 | v257(n), v2(v257(n)) not in
   {11, 12, 13, 14, 15, 16, 18}, and 41 additional odd a/8 divisor exclusions.
3. The global balance splits into disjoint simple-prime sets X, Y covering all
   simple odd primes of n, with d = log2(257^j) <= a, 2 <= j <= e (eliminating
   j = 1), exact 257-adic ledgers, atomic block {3, 5}, and supplier p5 = 19 mod 30.
4. Splitting exhaustively on ({3, 5} <= X vs Y) and (7 in X vs Y) yields four
   disjoint structural branches H1..H4 with sharp rational ratio bounds and
   monotone (257/256)^j windows excluding 87 values of j < 178.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R2_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (one_add_le_B step_ge facts exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one one_add_pow_dvd_of_odd_mul prod_eq_two_mul exists_quot_mod
   zleaf_form B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2 (master_leaf zmass_257)

def H1 : Prop :=
  ∃ B : ℕ → ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → ¬ 257 ∣ padicValNat 2 n →
    1024 ∣ n.factorization 257 →
    (∀ k ∈ ({11, 12, 13, 14, 15, 16, 18} : Finset ℕ),
      n.factorization 257 % (2 * 2 ^ k) ≠ 2 ^ k) →
    (∀ d ∈ ({3, 5, 7, 11, 17, 19, 29, 31, 37, 43, 47, 53, 67, 97, 103, 113,
        131, 163, 191, 211, 223, 227, 233, 239, 263, 277, 317, 331, 359, 373,
        383, 409, 419, 443, 463, 479, 487, 503, 523, 547, 587, 613, 701, 739,
        821, 863, 907, 941, 953, 991, 1019, 1091, 1193} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d) →
    ∀ (X Y : Finset ℕ) (j : ℕ),
      let a := padicValNat 2 n
      let e := n.factorization 257
      let d := (257 ^ j).log2
      Disjoint X Y →
      X ∪ Y = (n.primeFactors.erase 2).filter (fun r => r ≠ 257) →
      (∀ p ∈ X, p ≠ 5 → p % 3 ≠ 2) → (∀ p ∈ Y, p ≠ 5 → p % 3 ≠ 2) →
      155 ≤ j → j ≤ e → 8 * j ≤ d → d ≤ a → 1240 ≤ a →
      (2 ^ a + 1) * (∏ p ∈ X, (p + 1)) = 2 ^ (a - d) * 257 ^ j * (∏ p ∈ X, p) →
      (257 ^ e + 1) * (∏ p ∈ Y, (p + 1)) = 2 ^ (d + 1) * 257 ^ (e - j) * (∏ p ∈ Y, p) →
      j = 1 + ∑ p ∈ X, (p + 1).factorization 257 →
      e - j = ∑ p ∈ Y, (p + 1).factorization 257 →
      3 ∈ X → 5 ∈ X → 7 ∈ X → (∃ p5 ∈ X, p5 % 30 = 19) →
      (64 : ℚ) / 35 < (257 : ℚ) ^ j / (2 : ℚ) ^ d →
      ∏ p ∈ Y, (((p : ℚ) + 1) / (p : ℚ)) < 35 / 32 →
      a ≤ B (a / 8).minFac

def H2 : Prop :=
  ∃ B : ℕ → ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → ¬ 257 ∣ padicValNat 2 n →
    1024 ∣ n.factorization 257 →
    (∀ k ∈ ({11, 12, 13, 14, 15, 16, 18} : Finset ℕ),
      n.factorization 257 % (2 * 2 ^ k) ≠ 2 ^ k) →
    (∀ d ∈ ({3, 5, 7, 11, 17, 19, 29, 31, 37, 43, 47, 53, 67, 97, 103, 113,
        131, 163, 191, 211, 223, 227, 233, 239, 263, 277, 317, 331, 359, 373,
        383, 409, 419, 443, 463, 479, 487, 503, 523, 547, 587, 613, 701, 739,
        821, 863, 907, 941, 953, 991, 1019, 1091, 1193} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d) →
    ∀ (X Y : Finset ℕ) (j : ℕ),
      let a := padicValNat 2 n
      let e := n.factorization 257
      let d := (257 ^ j).log2
      Disjoint X Y →
      X ∪ Y = (n.primeFactors.erase 2).filter (fun r => r ≠ 257) →
      (∀ p ∈ X, p ≠ 5 → p % 3 ≠ 2) → (∀ p ∈ Y, p ≠ 5 → p % 3 ≠ 2) →
      ((121 ≤ j ∧ j ≤ 143) ∨ 178 ≤ j) → j ≤ e → 8 * j ≤ d → d ≤ a → 968 ≤ a →
      (2 ^ a + 1) * (∏ p ∈ X, (p + 1)) = 2 ^ (a - d) * 257 ^ j * (∏ p ∈ X, p) →
      (257 ^ e + 1) * (∏ p ∈ Y, (p + 1)) = 2 ^ (d + 1) * 257 ^ (e - j) * (∏ p ∈ Y, p) →
      j = 1 + ∑ p ∈ X, (p + 1).factorization 257 →
      e - j = ∑ p ∈ Y, (p + 1).factorization 257 →
      3 ∈ X → 5 ∈ X → 7 ∈ Y → (∃ p5 ∈ X, p5 % 30 = 19) →
      (8 : ℚ) / 5 < (257 : ℚ) ^ j / (2 : ℚ) ^ d →
      (257 : ℚ) ^ j / (2 : ℚ) ^ d < 7 / 4 →
      a ≤ B (a / 8).minFac

def H3 : Prop :=
  ∃ B : ℕ → ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → ¬ 257 ∣ padicValNat 2 n →
    1024 ∣ n.factorization 257 →
    (∀ k ∈ ({11, 12, 13, 14, 15, 16, 18} : Finset ℕ),
      n.factorization 257 % (2 * 2 ^ k) ≠ 2 ^ k) →
    (∀ d ∈ ({3, 5, 7, 11, 17, 19, 29, 31, 37, 43, 47, 53, 67, 97, 103, 113,
        131, 163, 191, 211, 223, 227, 233, 239, 263, 277, 317, 331, 359, 373,
        383, 409, 419, 443, 463, 479, 487, 503, 523, 547, 587, 613, 701, 739,
        821, 863, 907, 941, 953, 991, 1019, 1091, 1193} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d) →
    ∀ (X Y : Finset ℕ) (j : ℕ),
      let a := padicValNat 2 n
      let e := n.factorization 257
      let d := (257 ^ j).log2
      Disjoint X Y →
      X ∪ Y = (n.primeFactors.erase 2).filter (fun r => r ≠ 257) →
      (∀ p ∈ X, p ≠ 5 → p % 3 ≠ 2) → (∀ p ∈ Y, p ≠ 5 → p % 3 ≠ 2) →
      ((35 ≤ j ∧ j ≤ 57) ∨ 178 ≤ j) → j ≤ e → 8 * j ≤ d → d ≤ a → 280 ≤ a →
      (2 ^ a + 1) * (∏ p ∈ X, (p + 1)) = 2 ^ (a - d) * 257 ^ j * (∏ p ∈ X, p) →
      (257 ^ e + 1) * (∏ p ∈ Y, (p + 1)) = 2 ^ (d + 1) * 257 ^ (e - j) * (∏ p ∈ Y, p) →
      j = 1 + ∑ p ∈ X, (p + 1).factorization 257 →
      e - j = ∑ p ∈ Y, (p + 1).factorization 257 →
      7 ∈ X → 3 ∈ Y → 5 ∈ Y → (∃ p5 ∈ Y, p5 % 30 = 19) →
      (8 : ℚ) / 7 < (257 : ℚ) ^ j / (2 : ℚ) ^ d →
      (257 : ℚ) ^ j / (2 : ℚ) ^ d < 5 / 4 →
      a ≤ B (a / 8).minFac

def H4 : Prop :=
  ∃ B : ℕ → ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → ¬ 257 ∣ padicValNat 2 n →
    1024 ∣ n.factorization 257 →
    (∀ k ∈ ({11, 12, 13, 14, 15, 16, 18} : Finset ℕ),
      n.factorization 257 % (2 * 2 ^ k) ≠ 2 ^ k) →
    (∀ d ∈ ({3, 5, 7, 11, 17, 19, 29, 31, 37, 43, 47, 53, 67, 97, 103, 113,
        131, 163, 191, 211, 223, 227, 233, 239, 263, 277, 317, 331, 359, 373,
        383, 409, 419, 443, 463, 479, 487, 503, 523, 547, 587, 613, 701, 739,
        821, 863, 907, 941, 953, 991, 1019, 1091, 1193} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d) →
    ∀ (X Y : Finset ℕ) (j : ℕ),
      let a := padicValNat 2 n
      let e := n.factorization 257
      let d := (257 ^ j).log2
      Disjoint X Y →
      X ∪ Y = (n.primeFactors.erase 2).filter (fun r => r ≠ 257) →
      (∀ p ∈ X, p ≠ 5 → p % 3 ≠ 2) → (∀ p ∈ Y, p ≠ 5 → p % 3 ≠ 2) →
      ((2 ≤ j ∧ j ≤ 22) ∨ 178 ≤ j) → j ≤ e → 8 * j ≤ d → d ≤ a →
      (2 ^ a + 1) * (∏ p ∈ X, (p + 1)) = 2 ^ (a - d) * 257 ^ j * (∏ p ∈ X, p) →
      (257 ^ e + 1) * (∏ p ∈ Y, (p + 1)) = 2 ^ (d + 1) * 257 ^ (e - j) * (∏ p ∈ Y, p) →
      j = 1 + ∑ p ∈ X, (p + 1).factorization 257 →
      e - j = ∑ p ∈ Y, (p + 1).factorization 257 →
      3 ∈ Y → 5 ∈ Y → 7 ∈ Y → (∃ p5 ∈ Y, p5 % 30 = 19) →
      (∃ r ∈ X, 257 ∣ r + 1) →
      (257 : ℚ) ^ j / (2 : ℚ) ^ d < 35 / 32 →
      ∏ p ∈ X, (((p : ℚ) + 1) / (p : ℚ)) < 35 / 32 →
      a ≤ B (a / 8).minFac

-- Section 1. Sharp Graham master_leaf weight theorems forcing 5|n, 3|n, not 11|n, and 7|n.

lemma eq_two_pow_mul_of_lt_sq {p c : ℕ} (hc : c.Prime) (hc257 : c < 257)
    (hd : c ∣ p + 1) (hlt : p + 1 < c * c)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') :
    ∃ k : ℕ, p + 1 = c * 2 ^ k ∧ 2 ^ k < c := by
  obtain ⟨m, hm⟩ := hd
  have hm_lt : m < c := by nlinarith [hc.pos]
  have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hm; omega
  have hodd1 : m / 2 ^ m.factorization 2 = 1 := by
    set u := m / 2 ^ m.factorization 2
    by_contra hu1
    set q := u.minFac
    have hqp : q.Prime := Nat.minFac_prime hu1
    have hqu : q ∣ u := Nat.minFac_dvd u
    have hqm : q ∣ m := hqu.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd m 2))
    have hq2 : q ≠ 2 := by
      intro h2
      have h2u : 2 ∣ u := h2 ▸ hqu
      have hpow := Nat.ordProj_dvd m 2
      have hsucc : 2 ^ (m.factorization 2 + 1) ∣ m := by
        rw [pow_succ]
        have := Nat.mul_dvd_mul_left (2 ^ m.factorization 2) h2u
        rwa [Nat.mul_div_cancel' hpow] at this
      have := (Nat.prime_two.pow_dvd_iff_le_factorization hm0).mp hsucc
      omega
    have hqle : q ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hqm
    have hq257 : q ∉ ({257} : Finset ℕ) := by simp; omega
    have hqd : q ∣ p + 1 := hm ▸ hqm.mul_left c
    have := hmin q hqp hq2 hq257 hqd
    omega
  have hmul := Nat.ordProj_mul_ordCompl_eq_self m 2
  change 2 ^ m.factorization 2 * (m / 2 ^ m.factorization 2) = m at hmul
  rw [hodd1, mul_one] at hmul
  refine ⟨m.factorization 2, ?_, ?_⟩
  · rw [hm, hmul]
  · rw [hmul]; exact hm_lt

lemma two_pow_lt_bound {k B : ℕ} (h : 2 ^ k < B) (hB : B ≤ 64) : k ≤ 5 := by
  by_contra hk
  have : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  omega

lemma child_ge_of_c5 {p : ℕ} (hp : p.Prime) (hd : 5 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 5 ≤ c') :
    19 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk, hk5⟩ := eq_two_pow_mul_of_lt_sq (by norm_num) (by decide) hd (by omega) hmin
  have hk2 : k ≤ 2 := by
    by_contra h3
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  interval_cases k <;> norm_num at hk
  · have : p = 4 := by omega
    subst this; norm_num at hp
  · have : p = 9 := by omega
    subst this; norm_num at hp
  · omega

lemma child_ge_of_c7 {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 7 ≤ c') :
    p = 13 ∨ 49 ≤ p := by
  by_cases hlt : p + 1 < 49
  · left
    obtain ⟨k, hk, hk7⟩ := eq_two_pow_mul_of_lt_sq (by norm_num) (by decide) hd hlt hmin
    have hk2 : k ≤ 2 := by
      by_contra h3
      have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    interval_cases k <;> norm_num at hk
    · have : p = 6 := by omega
      subst this; norm_num at hp
    · omega
    · have : p = 27 := by omega
      subst this; norm_num at hp
  · right
    by_cases h48 : p = 48
    · subst h48; norm_num at hp
    · omega

lemma child_ge_of_c11 {p : ℕ} (hp : p.Prime) (hd : 11 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 11 ≤ c') :
    p = 43 ∨ 121 ≤ p := by
  by_cases hlt : p + 1 < 121
  · left
    obtain ⟨k, hk, hk11⟩ := eq_two_pow_mul_of_lt_sq (by norm_num) (by decide) hd hlt hmin
    have hk3 : k ≤ 3 := by
      by_contra h4
      have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    interval_cases k <;> norm_num at hk
    · have : p = 10 := by omega
      subst this; norm_num at hp
    · have : p = 21 := by omega
      subst this; norm_num at hp
    · omega
    · have : p = 87 := by omega
      subst this; norm_num at hp
  · right
    by_cases h120 : p = 120
    · subst h120; norm_num at hp
    · omega

lemma child_ge_of_c13 {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 13 ≤ c') :
    103 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk, hk13⟩ := eq_two_pow_mul_of_lt_sq (by norm_num) (by decide) hd (by omega) hmin
  have hk3 : k ≤ 3 := by
    by_contra h4
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  interval_cases k <;> norm_num at hk
  · have : p = 12 := by omega
    subst this; norm_num at hp
  · have : p = 25 := by omega
    subst this; norm_num at hp
  · have : p = 51 := by omega
    subst this; norm_num at hp
  · omega

lemma child_ge_of_c31 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 31 ≤ c') :
    p = 61 ∨ 500 ≤ p := by
  by_cases hlt : p < 500
  · left
    obtain ⟨k, hk, hk31⟩ := eq_two_pow_mul_of_lt_sq (by norm_num) (by decide) hd (by omega) hmin
    have hk4 : k ≤ 4 := by
      by_contra h5
      have : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    interval_cases k <;> norm_num at hk
    · have : p = 30 := by omega
      subst this; norm_num at hp
    · omega
    · have : p = 123 := by omega
      subst this; norm_num at hp
    · have : p = 247 := by omega
      subst this; norm_num at hp
    · have : p = 495 := by omega
      subst this; norm_num at hp
  · exact Or.inr (by omega)

lemma child_ge_of_c43 {p : ℕ} (hp : p.Prime) (hd : 43 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 43 ≤ c') :
    1849 ≤ p := by
  by_contra hlt
  by_cases h1848 : p = 1848
  · subst h1848; norm_num at hp
  obtain ⟨k, hk, hk43⟩ := eq_two_pow_mul_of_lt_sq (by norm_num) (by decide) hd (by omega) hmin
  have hk5 : k ≤ 5 := two_pow_lt_bound hk43 (by decide)
  interval_cases k <;> norm_num at hk
  · have : p = 42 := by omega
    subst this; norm_num at hp
  · have : p = 85 := by omega
    subst this; norm_num at hp
  · have : p = 171 := by omega
    subst this; norm_num at hp
  · have : p = 343 := by omega
    subst this; norm_num at hp
  · have : p = 687 := by omega
    subst this; norm_num at hp
  · have : p = 1375 := by omega
    subst this; norm_num at hp

lemma child_ge_of_c61 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 61 ≤ c') :
    487 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk, hk61⟩ := eq_two_pow_mul_of_lt_sq (by norm_num) (by decide) hd (by omega) hmin
  have hk2 : k ≤ 2 := by
    by_contra h3
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  interval_cases k <;> norm_num at hk
  · have : p = 60 := by omega
    subst this; norm_num at hp
  · have : p = 121 := by omega
    subst this; norm_num at hp
  · have : p = 243 := by omega
    subst this; norm_num at hp

lemma child_ge_of_c127 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 127 ≤ c') :
    2000 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk, hk127⟩ := eq_two_pow_mul_of_lt_sq (by norm_num) (by decide) hd (by omega) hmin
  have hk3 : k ≤ 3 := by
    by_contra h4
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  interval_cases k <;> norm_num at hk
  · have : p = 126 := by omega
    subst this; norm_num at hp
  · have : p = 253 := by omega
    subst this; norm_num at hp
  · have : p = 507 := by omega
    subst this; norm_num at hp
  · have : p = 1015 := by omega
    subst this; norm_num at hp

lemma zleaf_257_ok {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (hp : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)),
      p.Prime ∧ p ≠ 2) :
    257 ^ n.factorization 257 ≤ 1 + 257 ^ n.factorization 257 ∧
      ∀ L : Finset ℕ, L ⊆ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) →
        (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({257} : Finset ℕ)) ∧
          ¬ ∃ k, q + 1 = 2 ^ k) →
        ((1 + 257 ^ n.factorization 257 : ℕ) : ℚ) / (257 ^ n.factorization 257 : ℕ) *
          ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 2101 / 2097 := by
  refine ⟨Nat.le_add_left _ _, fun L hL hroot => ?_⟩
  have hz : Nat.Prime 257 := by norm_num
  have he := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hs 257).mpr rfl).2.2
  have hpow : (257 : ℚ) ^ 2 ≤ (257 : ℚ) ^ n.factorization 257 :=
    pow_le_pow_right₀ (by norm_num) he
  have ratio : ((1 + 257 ^ n.factorization 257 : ℕ) : ℚ) / (257 ^ n.factorization 257 : ℕ) ≤
      1 + 1 / (257 : ℚ) ^ 2 := by
    push_cast
    apply (div_le_iff₀ (by positivity)).mpr
    norm_num at hpow ⊢
    linarith
  apply (mul_le_mul_of_nonneg_right ratio (Finset.prod_nonneg fun q hq =>
    B_nonneg (hp q (hL hq)).1.one_lt.le)).trans
  exact zmass_257 L fun q hq => ⟨(hp q (hL hq)).1, zleaf_form hz (by decide)
    (hp q (hL hq)).1 (hp q (hL hq)).2 (hroot q hq).1 (hroot q hq).2⟩

lemma not_both_missing_5_11 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (h5 : ¬ 5 ∣ n) (h11 : ¬ 11 ∣ n) : padicValNat 2 n ≤ 9 := by
  by_contra! high
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 16 / 11 else if p = 7 then 64 / 51 else if p = 13 then 56 / 51
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hB : ∀ {p : ℕ}, p.Prime → 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    dsimp only [β]
    split_ifs with h3 h7 h13
    · subst p; norm_num
    · subst p; norm_num
    · subst p; norm_num
    · exact ⟨one_add_le_B hp.two_le, le_rfl⟩
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP, balance⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩) (by decide) hsimple
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
  have to_dvd : ∀ p ∈ P, p ∣ n := fun p h =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ n.factorization 257 → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, _, _, _, noSq, _, _⟩ := facts hP hK balance
  have val : 10 ≤ n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  apply master_leaf hP (N := {257}) (by simp [hz]) hK (zleaf_257_ok hn hs hP) balance
    val β (fun p h => hB (hP p h).1) ?_ (by norm_num [β]) (by norm_num [β])
  intro p hpP c _ hdvd hmin hne
  have hp := (hP p hpP).1
  have upper := (hB hp).2
  by_cases h3 : c = 3
  · subst c
    have hnsq3 : ¬ 3 * 3 ∣ p + 1 := noSq 3 (by decide) (by decide) (by decide) p hpP
    have h23 : 23 ≤ p := by
      by_contra! hlt
      have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (hP p hpP).2)
      have hp5 : p ≠ 5 := fun e => h5 (e ▸ to_dvd p hpP)
      have hp11 : p ≠ 11 := fun e => h11 (e ▸ to_dvd p hpP)
      have hp17 : p ≠ 17 := by rintro rfl; exact hnsq3 (by decide)
      omega
    exact step_ge (t := 23) (by decide) h23 upper (by norm_num [β])
  by_cases h7 : c = 7
  · subst c
    rcases child_ge_of_c7 hp hdvd hmin with rfl | h49
    · norm_num [β]
    · exact step_ge (t := 49) (by decide) h49 upper (by norm_num [β])
  by_cases h13 : c = 13
  · subst c
    exact step_ge (t := 103) (by decide) (child_ge_of_c13 hp hdvd hmin) upper (by norm_num [β])
  exact (hne (by simp [β, h3, h7, h13])).elim

lemma eleven_not_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (h11 : 11 ∣ n) : padicValNat 2 n ≤ 9 := by
  by_contra! high
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 82 / 55
    else if p = 7 then 64 / 51
    else if p = 11 then 123 / 110
    else if p = 13 then 56 / 51
    else if p = 31 then 256 / 243
    else if p = 43 then 41 / 40
    else if p = 61 then 248 / 243
    else if p = 127 then 101 / 100
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hB : ∀ {p : ℕ}, p.Prime → 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    dsimp only [β]
    split_ifs with h3 h7 h11' h13 h31 h43 h61 h127
    · subst p; norm_num
    · subst p; norm_num
    · subst p; norm_num
    · subst p; norm_num
    · subst p; norm_num
    · subst p; norm_num
    · subst p; norm_num
    · subst p; norm_num
    · exact ⟨one_add_le_B hp.two_le, le_rfl⟩
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP, balance⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩) (by decide) hsimple
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
  have h11P : 11 ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, h11, hn.2.ne'⟩⟩,
     by decide⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ n.factorization 257 → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, uniq, _, _, _, _, _⟩ := facts hP hK balance
  have val : 10 ≤ n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  apply master_leaf hP (N := {257}) (by simp [hz]) hK (zleaf_257_ok hn hs hP) balance
    val β (fun p h => hB (hP p h).1) ?_ (by norm_num [β]) (by norm_num [β])
  intro p hpP c _ hdvd hmin hne
  have hp := (hP p hpP).1
  have upper := (hB hp).2
  by_cases h3 : c = 3
  · subst c
    have hp11 : p = 11 := uniq 3 (by decide) (by decide) (by decide) p hpP 11 h11P hdvd (by decide)
    subst hp11; norm_num [β]
  by_cases h7 : c = 7
  · subst c
    rcases child_ge_of_c7 hp hdvd hmin with rfl | h49
    · norm_num [β]
    · exact step_ge (t := 49) (by decide) h49 upper (by norm_num [β])
  by_cases h11' : c = 11
  · subst c
    rcases child_ge_of_c11 hp hdvd hmin with rfl | h121
    · norm_num [β]
    · exact step_ge (t := 121) (by decide) h121 upper (by norm_num [β])
  by_cases h13 : c = 13
  · subst c
    exact step_ge (t := 103) (by decide) (child_ge_of_c13 hp hdvd hmin) upper (by norm_num [β])
  by_cases h31 : c = 31
  · subst c
    rcases child_ge_of_c31 hp hdvd hmin with rfl | h500
    · norm_num [β]
    · exact step_ge (t := 500) (by decide) h500 upper (by norm_num [β])
  by_cases h43 : c = 43
  · subst c
    exact step_ge (t := 1849) (by decide) (child_ge_of_c43 hp hdvd hmin) upper (by norm_num [β])
  by_cases h61 : c = 61
  · subst c
    exact step_ge (t := 487) (by decide) (child_ge_of_c61 hp hdvd hmin) upper (by norm_num [β])
  by_cases h127 : c = 127
  · subst c
    exact step_ge (t := 2000) (by decide) (child_ge_of_c127 hp hdvd hmin) upper (by norm_num [β])
  exact (hne (by simp [β, h3, h7, h11', h13, h31, h43, h61, h127])).elim

lemma five_dvd_of_gt_eight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (ha : padicValNat 2 n % 16 = 8) (h8 : 8 < padicValNat 2 n) : 5 ∣ n := by
  have ha10 : 10 ≤ padicValNat 2 n := by omega
  have hnot11 : ¬ 11 ∣ n := fun h11 => by
    have := eleven_not_dvd hn hs h11
    omega
  by_contra hnot5
  have := not_both_missing_5_11 hn hs hnot5 hnot11
  omega

lemma seven_dvd_of_five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (ha : padicValNat 2 n % 16 = 8) (h8 : 8 < padicValNat 2 n) (h5 : 5 ∣ n) : 7 ∣ n := by
  by_contra hnot7
  have ha10 : 10 ≤ padicValNat 2 n := by omega
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 16 / 9
    else if p = 5 then 4 / 3
    else if p = 7 then 1
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP, balance⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩) (by decide) hsimple
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
  have h5P : 5 ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn.2.ne'⟩⟩,
     by decide⟩
  have h7notP : 7 ∉ P := fun h7 =>
    hnot7 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h7).1))
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hpP
    have hp := (hP p hpP).1
    dsimp only [β]
    split_ifs with h3 h5' h7
    · subst p; norm_num
    · subst p; norm_num
    · subst p; exact (h7notP hpP).elim
    · exact ⟨one_add_le_B hp.two_le, le_rfl⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ n.factorization 257 → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, uniq, _, _, _, _, _⟩ := facts hP hK balance
  have val : 10 ≤ n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  apply master_leaf hP (N := {257}) (by simp [hz]) hK (zleaf_257_ok hn hs hP) balance
    val β hB ?_ (by norm_num [β]) (by norm_num [β])
  intro p hpP c hcP hdvd hmin hne
  have hp := (hP p hpP).1
  have upper := (hB p hpP).2
  by_cases h3 : c = 3
  · subst c
    have hp5 : p = 5 := uniq 3 (by decide) (by decide) (by decide) p hpP 5 h5P hdvd (by decide)
    subst hp5; norm_num [β]
  by_cases h5' : c = 5
  · subst c
    exact step_ge (t := 19) (by decide) (child_ge_of_c5 hp hdvd hmin) upper (by norm_num [β])
  by_cases h7 : c = 7
  · subst c; exact (h7notP hcP).elim
  exact (hne (by simp [β, h3, h5', h7])).elim

-- Section 2. Mod-3 obstruction engine, Lucas primality, not 257|a, kernel 2-adic sieve, and a/8 sieve.

lemma three_dvd_of_five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) (h5 : 5 ∣ n) : 3 ∣ n := by
  obtain ⟨_, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have h5pf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn.2.ne'⟩
  have h3src : 3 ∣ 1 + 5 ^ n.factorization 5 := by
    rw [hsimple 5 h5pf (by decide) (by decide), pow_one]; decide
  exact (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left
    (h3src.trans (prod_eq_two_mul hn ▸ Finset.dvd_prod_of_mem _ h5pf))

lemma mod3_ne_two_of_ne_five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) (h5 : 5 ∣ n)
    {p : ℕ} (hpP : p ∈ (n.primeFactors.erase 2).filter (fun r => r ≠ 257)) (hp5 : p ≠ 5) :
    p % 3 ≠ 2 := by
  intro hp3
  obtain ⟨_, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have h1 := (Finset.mem_filter.mp hpP).1
  have hpz : p ≠ 257 := (Finset.mem_filter.mp hpP).2
  have hpf := Finset.mem_of_mem_erase h1
  have hp2 : p ≠ 2 := Finset.ne_of_mem_erase h1
  have h5pf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn.2.ne'⟩
  have hsub : ({p, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hpf
    · rw [Finset.mem_singleton.mp ht]; exact h5pf
  have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun t => 1 + t ^ n.factorization t) hsub
  rw [Finset.prod_pair hp5, prod_eq_two_mul hn,
    hsimple p hpf hp2 hpz, hsimple 5 h5pf (by decide) (by decide), pow_one, pow_one] at hprod
  have h3p : 3 ∣ 1 + p := Nat.dvd_of_mod_eq_zero (by omega)
  have h9 : 3 ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul h3p (by decide : 3 ∣ 1 + 5)).trans hprod
  have h9n := (by decide : (3 ^ 2).Coprime 2).dvd_of_dvd_mul_left h9
  have := (hs 3).mp ⟨Nat.prime_three, by decide, h9n⟩
  omega

lemma residue_obstruction_div {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) (h5 : 5 ∣ n)
    (hr2 : r.Coprime 2) (hr5 : ¬ 5 ∣ r) (hrz : ¬ 257 ∣ r) (hr3 : r % 3 = 2)
    (hd : r ∣ 2 * n) : False := by
  have hrn : r ∣ n := hr2.dvd_of_dvd_mul_left hd
  obtain ⟨p, hp, hpr, hp3⟩ := exists_prime_mod3 r hr3
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) hpr dvd_rfl) hr2
  have hp5 : p ≠ 5 := fun h => hr5 (h ▸ hpr)
  have hpz : p ≠ 257 := fun h => hrz (h ▸ hpr)
  have hpP : p ∈ (n.primeFactors.erase 2).filter (fun q => q ≠ 257) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2,
      Nat.mem_primeFactors.mpr ⟨hp, hpr.trans hrn, hn.2.ne'⟩⟩, hpz⟩
  exact mod3_ne_two_of_ne_five hn hs h5 hpP hp5 hp3

lemma seed_dvd_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 16 = 8) : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
  have h2dvd : 2 ∣ n := by
    by_contra h2
    have h0 : padicValNat 2 n = 0 := padicValNat.eq_zero_of_not_dvd h2
    omega
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn.2.ne'⟩
  have hsrc : 1 + 2 ^ n.factorization 2 ∣ 2 * n :=
    prod_eq_two_mul hn ▸ Finset.dvd_prod_of_mem _ h2pf
  rwa [Nat.factorization_def n Nat.prime_two, add_comm] at hsrc

lemma kernel_dvd_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) :
    257 ^ n.factorization 257 + 1 ∣ 2 * n := by
  obtain ⟨hzn, _⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, hn.2.ne'⟩
  have hsrc : 1 + 257 ^ n.factorization 257 ∣ 2 * n :=
    prod_eq_two_mul hn ▸ Finset.dvd_prod_of_mem _ hzpf
  rwa [add_comm] at hsrc

lemma succ_dvd_two_mul_of_simple {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 257)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ 257) (hpn : p ∣ n) : p + 1 ∣ 2 * n := by
  obtain ⟨_, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩
  have hsrc : 1 + p ^ n.factorization p ∣ 2 * n :=
    prod_eq_two_mul hn ▸ Finset.dvd_prod_of_mem _ hpf
  rw [hsimple p hpf hp2 hpz, pow_one, add_comm] at hsrc
  exact hsrc

lemma not_dvd_257_a {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (ha : padicValNat 2 n % 16 = 8) (h5 : 5 ∣ n) : ¬ 257 ∣ padicValNat 2 n := by
  rintro ⟨k, hk⟩
  have hkmod : k % 16 = 8 := by
    have : (257 * k) % 16 = 8 := hk ▸ ha
    rw [Nat.mul_mod, show 257 % 16 = 1 by decide, one_mul, Nat.mod_mod] at this
    exact this
  have hclass : padicValNat 2 n % (2 * 2056) = 2056 := by
    have := Nat.mod_add_div k 16
    rw [hk]
    omega
  have hseed : 1 + 2 ^ 2056 ∣ 2 ^ padicValNat 2 n + 1 := by
    simpa only [add_comm (2 ^ padicValNat 2 n) 1] using
      (one_add_pow_dvd_of_odd_mul (z := 2) hclass)
  have hb : 278174343833594068481 ∣ 1 + 2 ^ 2056 := by
    rw [show (2056 : ℕ) = 64 * 32 + 8 by decide, pow_add, pow_mul, ← ZMod.natCast_eq_zero_iff]
    push_cast
    reduce_mod_char
  exact residue_obstruction_div hn hs h5 (by decide) (by decide) (by decide) (by decide)
    (hb.trans (hseed.trans (seed_dvd_two_mul hn ha)))

lemma seed_val_257_eq_one {a : ℕ} (ha : a % 16 = 8) (hnot : ¬ 257 ∣ a) :
    (2 ^ a + 1).factorization 257 = 1 := by
  let m := 2 * (a / 16) + 1
  have hform : a = 8 * m := by
    dsimp [m]
    have := Nat.mod_add_div a 16
    omega
  have hm : Odd m := ⟨a / 16, rfl⟩
  obtain ⟨Q, hQ, hmod⟩ := exists_quot_mod (z := 256) hm
  have hprod : 2 ^ a + 1 = 257 * Q := calc
    2 ^ a + 1 = 2 ^ (8 * m) + 1 := congrArg (fun t : ℕ => 2 ^ t + 1) hform
    _ = 257 * Q := by
      rw [pow_mul]
      change 256 ^ m + 1 = 257 * Q
      simpa only [add_comm (256 ^ m) 1] using hQ
  have hfree : ¬ 257 ∣ Q := by
    intro hd
    have hQ0 := Nat.mod_eq_zero_of_dvd hd
    have hm0 : 257 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    apply hnot
    rw [hform]
    exact hm0.mul_left 8
  have hQpos : Q ≠ 0 := by rintro rfl; exact hfree (dvd_zero 257)
  rw [hprod, Nat.factorization_mul (by decide) hQpos, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hfree, Nat.add_zero]
  exact (by norm_num : Nat.Prime 257).factorization_self

lemma lucas_ne_one {p c : ℕ} {x : ZMod p} [NeZero p]
    (h1 : 1 < c) (h2 : c < p) (hx : x = (c : ZMod p)) : x ≠ 1 := by
  intro h
  have hv := congrArg ZMod.val (hx.symm.trans h)
  have h1cast : (1 : ZMod p) = ((1 : ℕ) : ZMod p) := by norm_num
  rw [h1cast, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h2,
    Nat.mod_eq_of_lt (by omega)] at hv
  omega

lemma prime_319489 : Nat.Prime 319489 := by
  refine lucas_primality 319489 (23 : ZMod 319489) (by reduce_mod_char) (fun q hq hd => ?_)
  have hf : 319489 - 1 = 2 ^ 13 * 3 * 13 := by norm_num
  rw [hf] at hd
  rcases hq.dvd_mul.mp hd with h1 | h13
  · rcases hq.dvd_mul.mp h1 with h2 | h3
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
      subst this
      exact lucas_ne_one (c := 319488) (by decide) (by decide) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3
      subst this
      exact lucas_ne_one (c := 288206) (by decide) (by decide) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h13
    subst this
    exact lucas_ne_one (c := 26620) (by decide) (by decide) (by reduce_mod_char)

lemma prime_786433 : Nat.Prime 786433 := by
  refine lucas_primality 786433 (10 : ZMod 786433) (by reduce_mod_char) (fun q hq hd => ?_)
  have hf : 786433 - 1 = 2 ^ 18 * 3 := by norm_num
  rw [hf] at hd
  rcases hq.dvd_mul.mp hd with h2 | h3
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
    subst this
    exact lucas_ne_one (c := 786432) (by decide) (by decide) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3
    subst this
    exact lucas_ne_one (c := 392448) (by decide) (by decide) (by reduce_mod_char)

lemma prime_383521 : Nat.Prime 383521 := by
  refine lucas_primality 383521 (11 : ZMod 383521) (by reduce_mod_char) (fun q hq hd => ?_)
  have hf : 383521 - 1 = 2 ^ 5 * 3 * 5 * 17 * 47 := by norm_num
  rw [hf] at hd
  rcases hq.dvd_mul.mp hd with h1 | h47
  · rcases hq.dvd_mul.mp h1 with h2 | h17
    · rcases hq.dvd_mul.mp h2 with h3 | h5
      · rcases hq.dvd_mul.mp h3 with h2' | h3'
        · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2')
          subst this; exact lucas_ne_one (c := 383520) (by decide) (by decide) (by reduce_mod_char)
        · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3'
          subst this; exact lucas_ne_one (c := 267000) (by decide) (by decide) (by reduce_mod_char)
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5
        subst this; exact lucas_ne_one (c := 340710) (by decide) (by decide) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h17
      subst this; exact lucas_ne_one (c := 320781) (by decide) (by decide) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h47
    subst this; exact lucas_ne_one (c := 176314) (by decide) (by decide) (by reduce_mod_char)

lemma prime_782209 : Nat.Prime 782209 := by
  refine lucas_primality 782209 (17 : ZMod 782209) (by reduce_mod_char) (fun q hq hd => ?_)
  have hf : 782209 - 1 = 2 ^ 7 * 3 ^ 2 * 7 * 97 := by norm_num
  rw [hf] at hd
  rcases hq.dvd_mul.mp hd with h1 | h97
  · rcases hq.dvd_mul.mp h1 with h2 | h7
    · rcases hq.dvd_mul.mp h2 with h2' | h3'
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2')
        subst this; exact lucas_ne_one (c := 782208) (by decide) (by decide) (by reduce_mod_char)
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3')
        subst this; exact lucas_ne_one (c := 235594) (by decide) (by decide) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h7
      subst this; exact lucas_ne_one (c := 557483) (by decide) (by decide) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h97
    subst this; exact lucas_ne_one (c := 232321) (by decide) (by decide) (by reduce_mod_char)

lemma prime_4278255361 : Nat.Prime 4278255361 := by
  refine lucas_primality 4278255361 (23 : ZMod 4278255361) (by reduce_mod_char) (fun q hq hd => ?_)
  have hf : 4278255361 - 1 = 2 ^ 8 * 3 * 5 * 17 * 65537 := by norm_num
  rw [hf] at hd
  rcases hq.dvd_mul.mp hd with h1 | h65
  · rcases hq.dvd_mul.mp h1 with h2 | h17
    · rcases hq.dvd_mul.mp h2 with h3 | h5
      · rcases hq.dvd_mul.mp h3 with h2' | h3'
        · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2')
          subst this; exact lucas_ne_one (c := 4278255360) (by decide) (by decide) (by reduce_mod_char)
        · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3'
          subst this; exact lucas_ne_one (c := 265752886) (by decide) (by decide) (by reduce_mod_char)
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5
        subst this; exact lucas_ne_one (c := 65536) (by decide) (by decide) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h17
      subst this; exact lucas_ne_one (c := 2887654611) (by decide) (by decide) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h65
    subst this; exact lucas_ne_one (c := 1936053211) (by decide) (by decide) (by reduce_mod_char)

lemma prime_2139127681 : Nat.Prime 2139127681 := by
  refine lucas_primality 2139127681 (14 : ZMod 2139127681) (by reduce_mod_char) (fun q hq hd => ?_)
  have hf : 2139127681 - 1 = 2 ^ 7 * 3 * 5 * 17 * 65537 := by norm_num
  rw [hf] at hd
  rcases hq.dvd_mul.mp hd with h1 | h65
  · rcases hq.dvd_mul.mp h1 with h2 | h17
    · rcases hq.dvd_mul.mp h2 with h3 | h5
      · rcases hq.dvd_mul.mp h3 with h2' | h3'
        · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2')
          subst this; exact lucas_ne_one (c := 2139127680) (by decide) (by decide) (by reduce_mod_char)
        · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3'
          subst this; exact lucas_ne_one (c := 1280083319) (by decide) (by decide) (by reduce_mod_char)
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5
        subst this; exact lucas_ne_one (c := 1177214020) (by decide) (by decide) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h17
      subst this; exact lucas_ne_one (c := 1566319278) (by decide) (by decide) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h65
    subst this; exact lucas_ne_one (c := 574960972) (by decide) (by decide) (by reduce_mod_char)

lemma prime_27361 : Nat.Prime 27361 := by
  refine lucas_primality 27361 (7 : ZMod 27361) (by reduce_mod_char) (fun q hq hd => ?_)
  have hf : 27361 - 1 = 2 ^ 5 * 3 ^ 2 * 5 * 19 := by norm_num
  rw [hf] at hd
  rcases hq.dvd_mul.mp hd with h1 | h19
  · rcases hq.dvd_mul.mp h1 with h2 | h5
    · rcases hq.dvd_mul.mp h2 with h2' | h3'
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2')
        subst this; exact lucas_ne_one (c := 27360) (by decide) (by decide) (by reduce_mod_char)
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3')
        subst this; exact lucas_ne_one (c := 286) (by decide) (by decide) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5
      subst this; exact lucas_ne_one (c := 1726) (by decide) (by decide) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h19
    subst this; exact lucas_ne_one (c := 10941) (by decide) (by decide) (by reduce_mod_char)

lemma prime_13681 : Nat.Prime 13681 := by
  refine lucas_primality 13681 (22 : ZMod 13681) (by reduce_mod_char) (fun q hq hd => ?_)
  have hf : 13681 - 1 = 2 ^ 4 * 3 ^ 2 * 5 * 19 := by norm_num
  rw [hf] at hd
  rcases hq.dvd_mul.mp hd with h1 | h19
  · rcases hq.dvd_mul.mp h1 with h2 | h5
    · rcases hq.dvd_mul.mp h2 with h2' | h3'
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2')
        subst this; exact lucas_ne_one (c := 13680) (by decide) (by decide) (by reduce_mod_char)
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3')
        subst this; exact lucas_ne_one (c := 1925) (by decide) (by decide) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5
      subst this; exact lucas_ne_one (c := 1636) (by decide) (by decide) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h19
    subst this; exact lucas_ne_one (c := 6257) (by decide) (by decide) (by reduce_mod_char)

lemma modular_witness {b d k : ℕ}
    (h : (fun r : ℕ => r ^ 2 % d)^[k] (b % d) + 1 = d) : d ∣ b ^ (2 ^ k) + 1 := by
  have it : ∀ j : ℕ, (fun r : ℕ => r ^ 2 % d)^[j] (b % d) = b ^ (2 ^ j) % d := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', ih, ← Nat.pow_mod, ← pow_mul, ← pow_succ]
  rw [it] at h
  have H := Nat.div_add_mod (b ^ (2 ^ k)) d
  refine ⟨b ^ (2 ^ k) / d + 1, ?_⟩
  rw [Nat.mul_add, Nat.mul_one]
  omega

lemma kill_kernel_level_direct {n k r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) (h5 : 5 ∣ n)
    (hcert : r.Coprime 2 ∧ ¬ 5 ∣ r ∧ ¬ 257 ∣ r ∧ r % 3 = 2 ∧
      (fun x : ℕ => x ^ 2 % r)^[k] (257 % r) + 1 = r) :
    n.factorization 257 % (2 * 2 ^ k) ≠ 2 ^ k := by
  intro hlev
  obtain ⟨hr2, hr5, hrz, hr3, hw⟩ := hcert
  have h1 : r ∣ 257 ^ (2 ^ k) + 1 := modular_witness hw
  have h2 : 1 + 257 ^ (2 ^ k) ∣ 1 + 257 ^ n.factorization 257 :=
    one_add_pow_dvd_of_odd_mul (z := 257) hlev
  rw [add_comm 1, add_comm 1] at h2
  exact residue_obstruction_div hn hs h5 hr2 hr5 hrz hr3
    (h1.trans (h2.trans (kernel_dvd_two_mul hn hs)))

lemma kill_kernel_level_step {n k p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 257) (h5 : 5 ∣ n)
    (hp : p.Prime)
    (hcert : p.Coprime 2 ∧ p ≠ 2 ∧ p ≠ 257 ∧
      (fun x : ℕ => x ^ 2 % p)^[k] (257 % p) + 1 = p ∧
      q.Coprime 2 ∧ ¬ 5 ∣ q ∧ ¬ 257 ∣ q ∧ q % 3 = 2 ∧ q ∣ p + 1) :
    n.factorization 257 % (2 * 2 ^ k) ≠ 2 ^ k := by
  intro hlev
  obtain ⟨hp2c, hp2, hpz, hw, hq2, hq5, hqz, hq3, hqp⟩ := hcert
  have h1 : p ∣ 257 ^ (2 ^ k) + 1 := modular_witness hw
  have h2 : 1 + 257 ^ (2 ^ k) ∣ 1 + 257 ^ n.factorization 257 :=
    one_add_pow_dvd_of_odd_mul (z := 257) hlev
  rw [add_comm 1, add_comm 1] at h2
  have hpn : p ∣ n := hp2c.dvd_of_dvd_mul_left (h1.trans (h2.trans (kernel_dvd_two_mul hn hs)))
  exact residue_obstruction_div hn hs h5 hq2 hq5 hqz hq3
    (hqp.trans (succ_dvd_two_mul_of_simple hn hs hp hp2 hpz hpn))

lemma kernel_2adic_sieve {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (he : Even (n.factorization 257)) (h5 : 5 ∣ n) :
    1024 ∣ n.factorization 257 ∧
      ∀ k ∈ ({11, 12, 13, 14, 15, 16, 18} : Finset ℕ),
        n.factorization 257 % (2 * 2 ^ k) ≠ 2 ^ k := by
  have hk1 : n.factorization 257 % (2 * 2 ^ 1) ≠ 2 ^ 1 := by
    intro hlev
    have h2 : 1 + 257 ^ 2 ∣ 1 + 257 ^ n.factorization 257 :=
      one_add_pow_dvd_of_odd_mul (z := 257) hlev
    rw [add_comm 1, add_comm 1] at h2
    have h25 : 5 ^ 2 ∣ 2 * n := (by decide : 5 ^ 2 ∣ 257 ^ 2 + 1).trans
      (h2.trans (kernel_dvd_two_mul hn hs))
    have h25n := (by decide : (5 ^ 2).Coprime 2).dvd_of_dvd_mul_left h25
    have := (hs 5).mp ⟨by norm_num, by decide, h25n⟩
    omega
  have hk2 : n.factorization 257 % (2 * 2 ^ 2) ≠ 2 ^ 2 :=
    kill_kernel_level_direct (r := 17) hn hs h5 (by decide +kernel)
  have hk3 : n.factorization 257 % (2 * 2 ^ 3) ≠ 2 ^ 3 :=
    kill_kernel_level_direct (r := 1601) hn hs h5 (by decide +kernel)
  have hk4 : n.factorization 257 % (2 * 2 ^ 4) ≠ 2 ^ 4 :=
    kill_kernel_level_direct (r := 25409) hn hs h5 (by decide +kernel)
  have hk5 : n.factorization 257 % (2 * 2 ^ 5) ≠ 2 ^ 5 :=
    kill_kernel_level_direct (r := 65537) hn hs h5 (by decide +kernel)
  have hk6 : n.factorization 257 % (2 * 2 ^ 6) ≠ 2 ^ 6 :=
    kill_kernel_level_step (p := 769) (q := 11) hn hs h5 (by norm_num) (by decide +kernel)
  have hk7 : n.factorization 257 % (2 * 2 ^ 7) ≠ 2 ^ 7 :=
    kill_kernel_level_direct (r := 19978241) hn hs h5 (by decide +kernel)
  have hk8 : n.factorization 257 % (2 * 2 ^ 8) ≠ 2 ^ 8 :=
    kill_kernel_level_direct (r := 25601) hn hs h5 (by decide +kernel)
  have hk9 : n.factorization 257 % (2 * 2 ^ 9) ≠ 2 ^ 9 :=
    kill_kernel_level_direct (r := 40961) hn hs h5 (by decide +kernel)
  have step2 : ∀ {m : ℕ}, m ∣ n.factorization 257 →
      n.factorization 257 % (2 * m) ≠ m → 2 * m ∣ n.factorization 257 := by
    intro m ⟨u, hu⟩ hne
    rw [hu] at hne ⊢
    have hu2 : u % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one u with h0 | h1
      · exact h0
      · exfalso
        apply hne
        rw [Nat.mul_comm 2 m, Nat.mul_mod_mul_left, h1, mul_one]
    obtain ⟨v, hv⟩ := Nat.dvd_of_mod_eq_zero hu2
    exact ⟨v, by rw [hv]; ring⟩
  have h1024 : 1024 ∣ n.factorization 257 := by
    have h4 := step2 (even_iff_two_dvd.mp he) hk1
    have h8 := step2 h4 hk2
    have h16 := step2 h8 hk3
    have h32 := step2 h16 hk4
    have h64 := step2 h32 hk5
    have h128 := step2 h64 hk6
    have h256 := step2 h128 hk7
    have h512 := step2 h256 hk8
    exact step2 h512 hk9
  refine ⟨h1024, ?_⟩
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact kill_kernel_level_direct (r := 114689) hn hs h5 (by decide +kernel)
  · exact kill_kernel_level_step (p := 319489) (q := 743) hn hs h5 prime_319489 (by decide +kernel)
  · exact kill_kernel_level_direct (r := 124665857) hn hs h5 (by decide +kernel)
  · exact kill_kernel_level_direct (r := 163841) hn hs h5 (by decide +kernel)
  · exact kill_kernel_level_direct (r := 11272193) hn hs h5 (by decide +kernel)
  · exact kill_kernel_level_step (p := 786433) (q := 11) hn hs h5 prime_786433 (by decide +kernel)
  · exact kill_kernel_level_direct (r := 26214401) hn hs h5 (by decide +kernel)

lemma kill_odd_a_direct {n d r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (ha : padicValNat 2 n % 16 = 8) (h5 : 5 ∣ n)
    (hr2 : r.Coprime 2) (hr5 : ¬ 5 ∣ r) (hrz : ¬ 257 ∣ r) (hr3 : r % 3 = 2)
    (hd : r ∣ 2 ^ (8 * d) + 1) :
    padicValNat 2 n % (16 * d) ≠ 8 * d := by
  intro hbad
  have hmod : padicValNat 2 n % (2 * (8 * d)) = 8 * d := by
    simpa only [← Nat.mul_assoc] using hbad
  have hpow : 1 + 2 ^ (8 * d) ∣ 1 + 2 ^ padicValNat 2 n :=
    one_add_pow_dvd_of_odd_mul (z := 2) hmod
  rw [add_comm 1, add_comm 1] at hpow
  exact residue_obstruction_div hn hs h5 hr2 hr5 hrz hr3
    (hd.trans (hpow.trans (seed_dvd_two_mul hn ha)))

lemma kill_odd_a_step {n d p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 257)
    (ha : padicValNat 2 n % 16 = 8) (h5 : 5 ∣ n)
    (hp : p.Prime) (hp2c : p.Coprime 2) (hp2 : p ≠ 2) (hpz : p ≠ 257)
    (hd : p ∣ 2 ^ (8 * d) + 1)
    (hq2 : q.Coprime 2) (hq5 : ¬ 5 ∣ q) (hqz : ¬ 257 ∣ q) (hq3 : q % 3 = 2) (hqp : q ∣ p + 1) :
    padicValNat 2 n % (16 * d) ≠ 8 * d := by
  intro hbad
  have hmod : padicValNat 2 n % (2 * (8 * d)) = 8 * d := by
    simpa only [← Nat.mul_assoc] using hbad
  have hpow : 1 + 2 ^ (8 * d) ∣ 1 + 2 ^ padicValNat 2 n :=
    one_add_pow_dvd_of_odd_mul (z := 2) hmod
  rw [add_comm 1, add_comm 1] at hpow
  have hpn : p ∣ n := hp2c.dvd_of_dvd_mul_left (hd.trans (hpow.trans (seed_dvd_two_mul hn ha)))
  exact residue_obstruction_div hn hs h5 hq2 hq5 hqz hq3
    (hqp.trans (succ_dvd_two_mul_of_simple hn hs hp hp2 hpz hpn))

lemma odd_a_sieve {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (ha : padicValNat 2 n % 16 = 8) (h5 : 5 ∣ n)
    (h12 : ∀ d ∈ ({3, 11, 29, 37, 53, 103, 113, 227, 239, 263, 277, 419} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d) :
    ∀ d ∈ ({3, 5, 7, 11, 17, 19, 29, 31, 37, 43, 47, 53, 67, 97, 103, 113,
        131, 163, 191, 211, 223, 227, 233, 239, 263, 277, 317, 331, 359, 373,
        383, 409, 419, 443, 463, 479, 487, 503, 523, 547, 587, 613, 701, 739,
        821, 863, 907, 941, 953, 991, 1019, 1091, 1193} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d := by
  have zdiv : ∀ (r d : ℕ),
      (((2 : ZMod r) ^ 64) ^ (d / 8) * (2 : ZMod r) ^ (8 * (d % 8)) + 1 = 0) →
      r ∣ 2 ^ (8 * d) + 1 := by
    intro r d h
    have hsplit : 8 * d = 64 * (d / 8) + 8 * (d % 8) := by omega
    rw [hsplit, pow_add, pow_mul, ← ZMod.natCast_eq_zero_iff]
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h12 3 (by decide)
  · -- d = 5: 4278255361 -> 2139127681 -> 10589741 (mod 3 = 2)
    intro hbad
    have hmod : padicValNat 2 n % (2 * (8 * 5)) = 8 * 5 := by simpa only [← Nat.mul_assoc] using hbad
    have hpow : 1 + 2 ^ (8 * 5) ∣ 1 + 2 ^ padicValNat 2 n := one_add_pow_dvd_of_odd_mul (z := 2) hmod
    rw [add_comm 1, add_comm 1] at hpow
    have hp1n : 4278255361 ∣ n := (by decide : (4278255361 : ℕ).Coprime 2).dvd_of_dvd_mul_left
      ((zdiv 4278255361 5 (by reduce_mod_char)).trans (hpow.trans (seed_dvd_two_mul hn ha)))
    have hp2n : 2139127681 ∣ n := (by decide : (2139127681 : ℕ).Coprime 2).dvd_of_dvd_mul_left
      ((by decide : 2139127681 ∣ 4278255361 + 1).trans
        (succ_dvd_two_mul_of_simple hn hs prime_4278255361 (by decide) (by decide) hp1n))
    exact residue_obstruction_div hn hs h5 (r := 10589741) (by decide) (by decide) (by decide)
      (by decide) ((by decide : 10589741 ∣ 2139127681 + 1).trans
        (succ_dvd_two_mul_of_simple hn hs prime_2139127681 (by decide) (by decide) hp2n))
  · exact kill_odd_a_direct hn hs ha h5 (r := 5153) (by decide) (by decide) (by decide) (by decide) (zdiv 5153 7 (by reduce_mod_char))
  · exact h12 11 (by decide)
  · exact kill_odd_a_step hn hs ha h5 (p := 383521) (q := 113) prime_383521 (by decide) (by decide) (by decide) (zdiv 383521 17 (by reduce_mod_char)) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- d = 19: 27361 -> 13681 -> 6841 -> 11 (mod 3 = 2)
    intro hbad
    have hmod : padicValNat 2 n % (2 * (8 * 19)) = 8 * 19 := by simpa only [← Nat.mul_assoc] using hbad
    have hpow : 1 + 2 ^ (8 * 19) ∣ 1 + 2 ^ padicValNat 2 n := one_add_pow_dvd_of_odd_mul (z := 2) hmod
    rw [add_comm 1, add_comm 1] at hpow
    have hp1n : 27361 ∣ n := (by decide : (27361 : ℕ).Coprime 2).dvd_of_dvd_mul_left
      ((zdiv 27361 19 (by reduce_mod_char)).trans (hpow.trans (seed_dvd_two_mul hn ha)))
    have hp2n : 13681 ∣ n := (by decide : (13681 : ℕ).Coprime 2).dvd_of_dvd_mul_left
      ((by decide : 13681 ∣ 27361 + 1).trans
        (succ_dvd_two_mul_of_simple hn hs prime_27361 (by decide) (by decide) hp1n))
    have hp3n : 6841 ∣ n := (by decide : (6841 : ℕ).Coprime 2).dvd_of_dvd_mul_left
      ((by decide : 6841 ∣ 13681 + 1).trans
        (succ_dvd_two_mul_of_simple hn hs prime_13681 (by decide) (by decide) hp2n))
    exact residue_obstruction_div hn hs h5 (r := 11) (by decide) (by decide) (by decide)
      (by decide) ((by decide : 11 ∣ 6841 + 1).trans
        (succ_dvd_two_mul_of_simple hn hs (by norm_num) (by decide) (by decide) hp3n))
  · exact h12 29 (by decide)
  · exact kill_odd_a_step hn hs ha h5 (p := 8929) (q := 47) (by norm_num) (by decide) (by decide) (by decide) (zdiv 8929 31 (by reduce_mod_char)) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h12 37 (by decide)
  · exact kill_odd_a_step hn hs ha h5 (p := 4129) (q := 59) (by norm_num) (by decide) (by decide) (by decide) (zdiv 4129 43 (by reduce_mod_char)) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact kill_odd_a_direct hn hs ha h5 (r := 3308801) (by decide) (by decide) (by decide) (by decide) (zdiv 3308801 47 (by reduce_mod_char))
  · exact h12 53 (by decide)
  · exact kill_odd_a_direct hn hs ha h5 (r := 4289) (by decide) (by decide) (by decide) (by decide) (zdiv 4289 67 (by reduce_mod_char))
  · exact kill_odd_a_step hn hs ha h5 (p := 782209) (q := 11) prime_782209 (by decide) (by decide) (by decide) (zdiv 782209 97 (by reduce_mod_char)) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h12 103 (by decide)
  · exact h12 113 (by decide)
  · exact kill_odd_a_direct hn hs ha h5 (r := 1211489) (by decide) (by decide) (by decide) (by decide) (zdiv 1211489 131 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 41729) (by decide) (by decide) (by decide) (by decide) (zdiv 41729 163 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 6113) (by decide) (by decide) (by decide) (by decide) (zdiv 6113 191 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 94529) (by decide) (by decide) (by decide) (by decide) (zdiv 94529 211 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 784961) (by decide) (by decide) (by decide) (by decide) (zdiv 784961 223 (by reduce_mod_char))
  · exact h12 227 (by decide)
  · exact kill_odd_a_direct hn hs ha h5 (r := 7457) (by decide) (by decide) (by decide) (by decide) (zdiv 7457 233 (by reduce_mod_char))
  · exact h12 239 (by decide)
  · exact h12 263 (by decide)
  · exact h12 277 (by decide)
  · exact kill_odd_a_direct hn hs ha h5 (r := 40577) (by decide) (by decide) (by decide) (by decide) (zdiv 40577 317 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 275393) (by decide) (by decide) (by decide) (by decide) (zdiv 275393 331 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 11489) (by decide) (by decide) (by decide) (by decide) (zdiv 11489 359 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 23873) (by decide) (by decide) (by decide) (by decide) (zdiv 23873 373 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 122561) (by decide) (by decide) (by decide) (by decide) (zdiv 122561 383 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 261761) (by decide) (by decide) (by decide) (by decide) (zdiv 261761 409 (by reduce_mod_char))
  · exact h12 419 (by decide)
  · exact kill_odd_a_direct hn hs ha h5 (r := 99233) (by decide) (by decide) (by decide) (by decide) (zdiv 99233 443 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 118529) (by decide) (by decide) (by decide) (by decide) (zdiv 118529 463 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 15329) (by decide) (by decide) (by decide) (by decide) (zdiv 15329 479 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 451937) (by decide) (by decide) (by decide) (by decide) (zdiv 451937 487 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 16097) (by decide) (by decide) (by decide) (by decide) (zdiv 16097 503 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 686177) (by decide) (by decide) (by decide) (by decide) (zdiv 686177 523 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 1452833) (by decide) (by decide) (by decide) (by decide) (zdiv 1452833 547 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 131489) (by decide) (by decide) (by decide) (by decide) (zdiv 131489 587 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 39233) (by decide) (by decide) (by decide) (by decide) (zdiv 39233 613 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 22433) (by decide) (by decide) (by decide) (by decide) (zdiv 22433 701 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 47297) (by decide) (by decide) (by decide) (by decide) (zdiv 47297 739 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 1287329) (by decide) (by decide) (by decide) (by decide) (zdiv 1287329 821 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 27617) (by decide) (by decide) (by decide) (by decide) (zdiv 27617 863 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 58049) (by decide) (by decide) (by decide) (by decide) (zdiv 58049 907 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 30113) (by decide) (by decide) (by decide) (by decide) (zdiv 30113 941 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 30497) (by decide) (by decide) (by decide) (by decide) (zdiv 30497 953 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 348833) (by decide) (by decide) (by decide) (by decide) (zdiv 348833 991 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 32609) (by decide) (by decide) (by decide) (by decide) (zdiv 32609 1019 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 34913) (by decide) (by decide) (by decide) (by decide) (zdiv 34913 1091 (by reduce_mod_char))
  · exact kill_odd_a_direct hn hs ha h5 (r := 38177) (by decide) (by decide) (by decide) (by decide) (zdiv 38177 1193 (by reduce_mod_char))

-- Section 3. Source allocation, log2 split, 257-adic ledgers, j >= 2 elimination, and atomic block.

lemma allocate_powers {U V b e : ℕ} (E : U * V = 2 ^ b * 257 ^ e) :
    ∃ i j i' j' : ℕ, U = 2 ^ i * 257 ^ j ∧ V = 2 ^ i' * 257 ^ j' ∧ i + i' = b ∧ j + j' = e := by
  have hdiv : U ∣ 2 ^ b * 257 ^ e := E ▸ dvd_mul_right U V
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 257)).mp hv
  have hib : i + (b - i) = b := by omega
  have hje : j + (e - j) = e := by omega
  refine ⟨i, j, b - i, e - j, rfl, ?_, hib, hje⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ i * 257 ^ j)
  calc
    2 ^ i * 257 ^ j * V = 2 ^ b * 257 ^ e := E
    _ = 2 ^ i * 257 ^ j * (2 ^ (b - i) * 257 ^ (e - j)) := by
      conv_lhs => rw [← hib, ← hje, pow_add, pow_add]
      ring

lemma source_allocation {P : Finset ℕ} {U V b e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (E : U * V * (∏ p ∈ P, (p + 1)) = 2 ^ b * 257 ^ e * (∏ p ∈ P, p)) :
    ∃ X ⊆ P, ∃ i j i' j' : ℕ,
      U * (∏ p ∈ X, (p + 1)) = 2 ^ i * 257 ^ j * (∏ p ∈ X, p) ∧
      V * (∏ p ∈ P \ X, (p + 1)) = 2 ^ i' * 257 ^ j' * (∏ p ∈ P \ X, p) ∧
      i + i' = b ∧ j + j' = e := by
  induction P using Finset.induction_on_max generalizing U V with
  | empty =>
    obtain ⟨i, j, i', j', hU, hV, hb, he⟩ := allocate_powers (by simpa using E)
    exact ⟨∅, Finset.empty_subset _, i, j, i', j', by simpa using hU, by simpa using hV, hb, he⟩
  | insert p S hlt ih =>
    have hps : p ∉ S := fun h => (lt_irrefl p) (hlt p h)
    have hp := (hP p (Finset.mem_insert_self ..)).1
    have hpo := Nat.odd_iff.mp (hp.odd_of_ne_two (hP p (Finset.mem_insert_self ..)).2.1)
    have hS : ∀ t ∈ S, t.Prime ∧ t ≠ 2 ∧ t ≠ 257 := fun t ht => hP t (Finset.mem_insert_of_mem ht)
    simp only [Finset.prod_insert hps] at E
    have hrest : ¬ p ∣ ∏ t ∈ S, (t + 1) := by
      intro hd
      obtain ⟨t, ht, htd⟩ := hp.prime.exists_mem_finset_dvd hd
      have htlt := hlt t ht
      have hto := Nat.odd_iff.mp ((hS t ht).1.odd_of_ne_two (hS t ht).2.1)
      have htle := Nat.le_of_dvd (Nat.succ_pos t) htd
      omega
    have hnext : ¬ p ∣ p + 1 := fun h => hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp h))
    have hd : p ∣ U * V * ((p + 1) * ∏ t ∈ S, (t + 1)) := by
      rw [E]; exact (dvd_mul_right p _).mul_left _
    have hUV := hp.dvd_mul.mp ((hp.dvd_mul.mp hd).resolve_right
      (fun h => (hp.dvd_mul.mp h).elim hnext hrest))
    have reduce : ∀ {A B : ℕ},
        (p * A) * B * ((p + 1) * ∏ t ∈ S, (t + 1)) = 2 ^ b * 257 ^ e * (p * ∏ t ∈ S, t) →
        (A * (p + 1)) * B * (∏ t ∈ S, (t + 1)) = 2 ^ b * 257 ^ e * (∏ t ∈ S, t) := by
      intro A B h
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      simpa only [mul_assoc, mul_comm, mul_left_comm] using h
    rcases hUV with ⟨u, rfl⟩ | ⟨v, rfl⟩
    · obtain ⟨X, hX, i, j, i', j', hU, hV, hb, he⟩ := ih hS (reduce E)
      have hpx : p ∉ X := fun h => hps (hX h)
      have hcomp : insert p S \ insert p X = S \ X := by
        ext t
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        by_cases eq : t = p
        · subst t; simp [hps]
        · simp [eq]
      refine ⟨insert p X, Finset.insert_subset_insert p hX, i, j, i', j', ?_, ?_, hb, he⟩
      · simp only [Finset.prod_insert hpx]
        simpa only [mul_assoc, mul_comm, mul_left_comm] using congrArg (p * ·) hU
      · simpa only [hcomp] using hV
    · have hswap : (p * v) * U * ((p + 1) * ∏ t ∈ S, (t + 1)) = 2 ^ b * 257 ^ e * (p * ∏ t ∈ S, t) := by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using E
      have hback : U * (v * (p + 1)) * (∏ t ∈ S, (t + 1)) = 2 ^ b * 257 ^ e * (∏ t ∈ S, t) := by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using reduce hswap
      obtain ⟨X, hX, i, j, i', j', hU, hV, hb, he⟩ := ih hS hback
      have hpx : p ∉ X := fun h => hps (hX h)
      have hpc : p ∉ S \ X := fun h => hps (Finset.mem_sdiff.mp h).1
      refine ⟨X, hX.trans (Finset.subset_insert _ _), i, j, i', j', hU, ?_, hb, he⟩
      rw [Finset.insert_sdiff_of_notMem _ hpx]
      simp only [Finset.prod_insert hpc]
      simpa only [mul_assoc, mul_comm, mul_left_comm] using congrArg (p * ·) hV

lemma log2_and_ledgers {a e i j i' j' : ℕ} {X Y : Finset ℕ}
    (ha : a % 16 = 8) (hno257 : ¬ 257 ∣ a) (hepos : 0 < e)
    (hX : ∀ p ∈ X, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (hY : ∀ p ∈ Y, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (hi : i + i' = a + 1) (hj : j + j' = e)
    (EX : (2 ^ a + 1) * (∏ p ∈ X, (p + 1)) = 2 ^ i * 257 ^ j * (∏ p ∈ X, p))
    (EY : (257 ^ e + 1) * (∏ p ∈ Y, (p + 1)) = 2 ^ i' * 257 ^ j' * (∏ p ∈ Y, p)) :
    let d := (257 ^ j).log2
    1 ≤ j ∧ j ≤ e ∧ i' = d + 1 ∧ i = a - d ∧ 8 * j ≤ d ∧ d ≤ a ∧
      j = 1 + ∑ p ∈ X, (p + 1).factorization 257 ∧
      e - j = ∑ p ∈ Y, (p + 1).factorization 257 := by
  have hz : Nat.Prime 257 := by norm_num
  have hPXpos : 0 < ∏ p ∈ X, p := Finset.prod_pos fun p hp => (hX p hp).1.pos
  have hPYpos : 0 < ∏ p ∈ Y, p := Finset.prod_pos fun p hp => (hY p hp).1.pos
  have hXle : ∏ p ∈ X, p ≤ ∏ p ∈ X, (p + 1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  have hYle : ∏ p ∈ Y, p ≤ ∏ p ∈ Y, (p + 1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  have hlt1 : 2 ^ a < 2 ^ i * 257 ^ j := by
    have hmul : 2 ^ a * ∏ p ∈ X, p < 2 ^ i * 257 ^ j * ∏ p ∈ X, p := calc
      2 ^ a * ∏ p ∈ X, p < (2 ^ a + 1) * ∏ p ∈ X, p :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hPXpos
      _ ≤ (2 ^ a + 1) * ∏ p ∈ X, (p + 1) := Nat.mul_le_mul_left _ hXle
      _ = 2 ^ i * 257 ^ j * ∏ p ∈ X, p := EX
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hlt2 : 257 ^ j < 2 ^ i' := by
    have hmul : 257 ^ e * ∏ p ∈ Y, p < 2 ^ i' * 257 ^ j' * ∏ p ∈ Y, p := calc
      257 ^ e * ∏ p ∈ Y, p < (257 ^ e + 1) * ∏ p ∈ Y, p :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hPYpos
      _ ≤ (257 ^ e + 1) * ∏ p ∈ Y, (p + 1) := Nat.mul_le_mul_left _ hYle
      _ = 2 ^ i' * 257 ^ j' * ∏ p ∈ Y, p := EY
    have h1 : 257 ^ e < 2 ^ i' * 257 ^ j' := Nat.lt_of_mul_lt_mul_right hmul
    rw [← hj, pow_add] at h1
    exact Nat.lt_of_mul_lt_mul_right h1
  have hi'pos : 1 ≤ i' := by
    by_contra h0
    have : i' = 0 := by omega
    rw [this, pow_zero] at hlt2
    have : 1 ≤ 257 ^ j := Nat.one_le_pow j 257 (by decide)
    omega
  have hlo : 2 ^ (i' - 1) < 257 ^ j := by
    have haeq : a = i + (i' - 1) := by omega
    rw [haeq, pow_add] at hlt1
    exact Nat.lt_of_mul_lt_mul_left hlt1
  have hlog : (257 ^ j).log2 = i' - 1 := by
    have hge : i' - 1 ≤ (257 ^ j).log2 :=
      (Nat.le_log2 (by positivity)).mpr hlo.le
    have hlt' : (257 ^ j).log2 < i' :=
      (Nat.log2_lt (by positivity)).mpr hlt2
    omega
  have hi'eq : i' = (257 ^ j).log2 + 1 := by omega
  have hieq : i = a - (257 ^ j).log2 := by omega
  have hda : (257 ^ j).log2 ≤ a := by omega
  have hseed1 : (2 ^ a + 1).factorization 257 = 1 := seed_val_257_eq_one ha hno257
  have hXne : (∏ p ∈ X, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hPXne : (∏ p ∈ X, p) ≠ 0 := hPXpos.ne'
  have hfvX : j = 1 + ∑ p ∈ X, (p + 1).factorization 257 := by
    have hfac := congrArg (fun m => m.factorization 257) EX
    rw [Nat.factorization_mul (by positivity) hXne, Finsupp.add_apply, hseed1,
      Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
      Nat.factorization_mul (by positivity) hPXne, Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne (by decide),
      Nat.Prime.factorization_pow hz, Finsupp.single_eq_same, zero_add,
      Nat.factorization_prod_apply (fun p hp => (hX p hp).1.ne_zero)] at hfac
    have hsum0 : ∑ p ∈ X, p.factorization 257 = 0 := Finset.sum_eq_zero fun p hp =>
      Nat.factorization_eq_zero_of_not_dvd fun hd =>
        (hX p hp).2.2 ((Nat.prime_dvd_prime_iff_eq hz (hX p hp).1).mp hd).symm
    rw [hsum0, add_zero] at hfac
    exact hfac.symm
  have hj1 : 1 ≤ j := by omega
  have h8jd : 8 * j ≤ (257 ^ j).log2 := by
    have h256 : 2 ^ (8 * j) ≤ 257 ^ j := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by decide) j
    exact (Nat.le_log2 (by positivity)).mpr h256
  have hYne : (∏ p ∈ Y, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hPYne : (∏ p ∈ Y, p) ≠ 0 := hPYpos.ne'
  have hfvY : e - j = ∑ p ∈ Y, (p + 1).factorization 257 := by
    have hfac := congrArg (fun m => m.factorization 257) EY
    have hnot257 : ¬ 257 ∣ 257 ^ e + 1 := by
      have : 257 ∣ 257 ^ e := dvd_pow_self 257 hepos.ne'
      intro h
      exact hz.not_dvd_one ((Nat.dvd_add_right this).mp h)
    rw [Nat.factorization_mul (by positivity) hYne, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot257, zero_add,
      Nat.factorization_prod_apply (fun p _ => Nat.add_one_ne_zero p),
      Nat.factorization_mul (by positivity) hPYne, Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne (by decide),
      Nat.Prime.factorization_pow hz, Finsupp.single_eq_same, zero_add,
      Nat.factorization_prod_apply (fun p hp => (hY p hp).1.ne_zero)] at hfac
    have hsum0 : ∑ p ∈ Y, p.factorization 257 = 0 := Finset.sum_eq_zero fun p hp =>
      Nat.factorization_eq_zero_of_not_dvd fun hd =>
        (hY p hp).2.2 ((Nat.prime_dvd_prime_iff_eq hz (hY p hp).1).mp hd).symm
    rw [hsum0, add_zero] at hfac
    omega
  exact ⟨hj1, by omega, hi'eq, hieq, h8jd, hda, hfvX, hfvY⟩

lemma j_ne_one {a e : ℕ} {X Y : Finset ℕ}
    (he2 : 2 ≤ e) (heven : Even e) (ha8 : 8 ≤ a)
    (hX : ∀ p ∈ X, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (hY : ∀ p ∈ Y, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (hY3 : ∀ p ∈ Y, p ≠ 5 → p % 3 ≠ 2)
    (h3 : 3 ∈ X ∪ Y) (h5 : 5 ∈ X ∪ Y) (h7 : 7 ∈ X ∪ Y)
    (EX : (2 ^ a + 1) * (∏ p ∈ X, (p + 1)) = 2 ^ (a - 8) * 257 * (∏ p ∈ X, p))
    (EY : (257 ^ e + 1) * (∏ p ∈ Y, (p + 1)) = 2 ^ 9 * 257 ^ (e - 1) * (∏ p ∈ Y, p)) :
    False := by
  have hXgt : ∀ q ∈ X, 256 < q := by
    intro q hq
    have hprod_pos : 0 < ∏ p ∈ X.erase q, p :=
      Finset.prod_pos fun p hp => (hX p (Finset.mem_of_mem_erase hp)).1.pos
    have hle : ∏ p ∈ X.erase q, p ≤ ∏ p ∈ X.erase q, (p + 1) :=
      Finset.prod_le_prod' fun p _ => Nat.le_succ p
    have hsplit1 := Finset.mul_prod_erase X (fun p => p + 1) hq
    have hsplit2 := Finset.mul_prod_erase X (fun p => p) hq
    have hlt : 2 ^ a * (q + 1) * ∏ p ∈ X.erase q, p <
        2 ^ (a - 8) * 257 * (q * ∏ p ∈ X.erase q, p) := calc
      2 ^ a * (q + 1) * ∏ p ∈ X.erase q, p
          < (2 ^ a + 1) * (q + 1) * ∏ p ∈ X.erase q, p := by
            have := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (2 ^ a))
              (Nat.mul_pos (Nat.succ_pos q) hprod_pos)
            simpa only [mul_assoc] using this
      _ ≤ (2 ^ a + 1) * ((q + 1) * ∏ p ∈ X.erase q, (p + 1)) := by
            rw [mul_assoc]
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle)
      _ = (2 ^ a + 1) * ∏ p ∈ X, (p + 1) := by rw [hsplit1]
      _ = 2 ^ (a - 8) * 257 * (q * ∏ p ∈ X.erase q, p) := by rw [EX, hsplit2]
    have ha_eq : 2 ^ a = 2 ^ (a - 8) * 256 := by
      have : a = (a - 8) + 8 := by omega
      conv_lhs => rw [this, pow_add]
      norm_num
    rw [ha_eq] at hlt
    have hlt' : 256 * (q + 1) * (2 ^ (a - 8) * ∏ p ∈ X.erase q, p) <
        257 * q * (2 ^ (a - 8) * ∏ p ∈ X.erase q, p) := by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hlt
    have := Nat.lt_of_mul_lt_mul_right hlt'
    omega
  have h3Y : 3 ∈ Y := (Finset.mem_union.mp h3).resolve_left fun h => by have := hXgt 3 h; omega
  have h5Y : 5 ∈ Y := (Finset.mem_union.mp h5).resolve_left fun h => by have := hXgt 5 h; omega
  have h7Y : 7 ∈ Y := (Finset.mem_union.mp h7).resolve_left fun h => by have := hXgt 7 h; omega
  set F : Finset ℕ := {3, 5, 7}
  have hFY : F ⊆ Y := by
    intro t ht
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  set Z := Y \ F
  have hYZ : Y = F ∪ Z := (Finset.union_sdiff_of_subset hFY).symm
  have hdisj : Disjoint F Z := Finset.disjoint_sdiff
  have hv2e : (257 ^ e + 1).factorization 2 = 1 := by
    obtain ⟨u, hu⟩ := even_iff_two_dvd.mp heven
    have hmod4 : (257 ^ e + 1) % 4 = 2 := by
      rw [hu, pow_mul, Nat.add_mod, Nat.pow_mod, show 257 ^ 2 % 4 = 1 by decide, one_pow]
      norm_num
    have h2 : 2 ^ 1 ∣ 257 ^ e + 1 := by rw [pow_one]; exact Nat.dvd_of_mod_eq_zero (by omega)
    have h4 : ¬ 2 ^ 2 ∣ 257 ^ e + 1 := fun h => by omega
    have hne : 257 ^ e + 1 ≠ 0 := by positivity
    have hge := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h2
    have hlt := mt (Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr h4
    omega
  have hYne : (∏ p ∈ Y, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hPYne : (∏ p ∈ Y, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hY p hp).1.ne_zero
  have hsum2 : ∑ p ∈ Y, (p + 1).factorization 2 = 8 := by
    have hfac := congrArg (fun m => m.factorization 2) EY
    rw [Nat.factorization_mul (by positivity) hYne, Finsupp.add_apply, hv2e,
      Nat.factorization_prod_apply (fun p _ => Nat.add_one_ne_zero p),
      Nat.factorization_mul (by positivity) hPYne, Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.Prime.factorization_pow (by norm_num : Nat.Prime 257), Finsupp.single_eq_of_ne (by decide),
      add_zero, Nat.factorization_prod_apply (fun p hp => (hY p hp).1.ne_zero)] at hfac
    have hodd0 : ∑ p ∈ Y, p.factorization 2 = 0 := Finset.sum_eq_zero fun p hp =>
      Nat.factorization_eq_zero_of_not_dvd fun hd =>
        (hY p hp).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hY p hp).1).mp hd).symm
    rw [hodd0, add_zero] at hfac
    omega
  have hsumZ : ∑ p ∈ Z, (p + 1).factorization 2 = 2 := by
    rw [hYZ, Finset.sum_union hdisj] at hsum2
    have hFsum : ∑ p ∈ F, (p + 1).factorization 2 = 6 := by
      rw [show F = {3, 5, 7} from rfl, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      have h4 : (3 + 1).factorization 2 = 2 := by
        rw [show 3 + 1 = 2 ^ 2 by decide, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
      have h6 : (5 + 1).factorization 2 = 1 := by
        rw [show 5 + 1 = 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
          Finsupp.add_apply, Nat.prime_two.factorization_self,
          Nat.factorization_eq_zero_of_not_dvd (by decide)]
      have h8' : (7 + 1).factorization 2 = 3 := by
        rw [show 7 + 1 = 2 ^ 3 by decide, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
      omega
    omega
  have hZge1 : ∀ p ∈ Z, 1 ≤ (p + 1).factorization 2 := fun p hp => by
    have hpY := (Finset.mem_sdiff.mp hp).1
    have hodd := Nat.odd_iff.mp ((hY p hpY).1.odd_of_ne_two (hY p hpY).2.1)
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : p + 1 ≠ 0)).mp
      (by rw [pow_one]; exact Nat.dvd_of_mod_eq_zero (by omega))
  have hZcard : Z.card ≤ 2 := by
    have h1 : Z.card = ∑ _p ∈ Z, 1 := by simp
    have h2 := Finset.sum_le_sum hZge1
    omega
  have hZge13 : ∀ p ∈ Z, 13 ≤ p ∧ p % 3 = 1 := fun p hp => by
    obtain ⟨hpY, hpF⟩ := Finset.mem_sdiff.mp hp
    have hp3' : p ≠ 3 := fun h => hpF (by simp [F, h])
    have hp5' : p ≠ 5 := fun h => hpF (by simp [F, h])
    have hp7' : p ≠ 7 := fun h => hpF (by simp [F, h])
    have hpr := (hY p hpY).1
    have h2le := hpr.two_le
    have hodd := Nat.odd_iff.mp (hpr.odd_of_ne_two (hY p hpY).2.1)
    have hmod3ne2 := hY3 p hpY hp5'
    have hmod3ne0 : p % 3 ≠ 0 := fun h0 =>
      hp3' ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hmod3 : p % 3 = 1 := by omega
    have h13 : 13 ≤ p := by
      by_contra hlt
      have : p = 7 := by omega
      exact hp7' this
    exact ⟨h13, hmod3⟩
  have hZeq : (257 ^ e + 1) * 3 * (∏ p ∈ Z, (p + 1)) = 840 * 257 ^ (e - 1) * (∏ p ∈ Z, p) := by
    rw [hYZ, Finset.prod_union hdisj, Finset.prod_union hdisj] at EY
    have hF1 : ∏ p ∈ F, (p + 1) = 192 := by decide
    have hF2 : ∏ p ∈ F, p = 105 := by decide
    rw [hF1, hF2] at EY
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 64)
    linarith
  have he_eq : 257 ^ e = 257 * 257 ^ (e - 1) := by
    have : e = (e - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hcard_cases : Z.card = 0 ∨ Z.card = 1 ∨ Z.card = 2 := by omega
  rcases hcard_cases with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsumZ; omega
  · obtain ⟨q, hqeq⟩ := Finset.card_eq_one.mp h1
    have hqZ : q ∈ Z := by rw [hqeq]; exact Finset.mem_singleton_self q
    have hq13 := (hZge13 q hqZ).1
    rw [hqeq, Finset.prod_singleton, Finset.prod_singleton] at hZeq
    have hpow_pos : 0 < 257 ^ (e - 1) := by positivity
    have hlo : 771 * (q + 1) * 257 ^ (e - 1) < 840 * q * 257 ^ (e - 1) := by nlinarith
    have hhi : 840 * q * 257 ^ (e - 1) ≤ 774 * (q + 1) * 257 ^ (e - 1) := by nlinarith
    have hlo' := Nat.lt_of_mul_lt_mul_right hlo
    have hhi' := Nat.le_of_mul_le_mul_right hhi hpow_pos
    omega
  · obtain ⟨q, r, hqr, hqreq⟩ := Finset.card_eq_two.mp h2
    have hqZ : q ∈ Z := by rw [hqreq]; simp
    have hrZ : r ∈ Z := by rw [hqreq]; simp
    have hq13 := hZge13 q hqZ
    have hr13 := hZge13 r hrZ
    rw [hqreq, Finset.sum_pair hqr] at hsumZ
    have hqv2 : (q + 1).factorization 2 = 1 := by
      have := hZge1 q hqZ; have := hZge1 r hrZ; omega
    have hrv2 : (r + 1).factorization 2 = 1 := by
      have := hZge1 q hqZ; have := hZge1 r hrZ; omega
    have hqmod4 : q % 4 = 1 := by
      have h4 : ¬ 2 ^ 2 ∣ q + 1 := fun h => by
        have := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : q + 1 ≠ 0)).mp h
        omega
      have hodd := Nat.odd_iff.mp ((hY q (Finset.mem_sdiff.mp hqZ).1).1.odd_of_ne_two
        (hY q (Finset.mem_sdiff.mp hqZ).1).2.1)
      omega
    have hrmod4 : r % 4 = 1 := by
      have h4 : ¬ 2 ^ 2 ∣ r + 1 := fun h => by
        have := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : r + 1 ≠ 0)).mp h
        omega
      have hodd := Nat.odd_iff.mp ((hY r (Finset.mem_sdiff.mp hrZ).1).1.odd_of_ne_two
        (hY r (Finset.mem_sdiff.mp hrZ).1).2.1)
      omega
    rw [hqreq, Finset.prod_pair hqr, Finset.prod_pair hqr] at hZeq
    have hpow_pos : 0 < 257 ^ (e - 1) := by positivity
    have hpow_ge : 257 ≤ 257 ^ (e - 1) := by
      have : 257 ^ 1 ≤ 257 ^ (e - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    have hlo : 771 * ((q + 1) * (r + 1)) < 840 * (q * r) := by
      apply Nat.lt_of_mul_lt_mul_right (a := 257 ^ (e - 1))
      have hgt : 257 * 257 ^ (e - 1) < 257 ^ e + 1 := by omega
      have hmul := Nat.mul_lt_mul_of_pos_right hgt (by positivity : 0 < 3 * ((q + 1) * (r + 1)))
      linarith
    have hhi : 257 * (840 * (q * r)) ≤ 66050 * 3 * ((q + 1) * (r + 1)) := by
      apply Nat.le_of_mul_le_mul_right _ hpow_pos
      have hle' : 257 * (257 ^ e + 1) ≤ 66050 * 257 ^ (e - 1) := by omega
      have hmul := Nat.mul_le_mul_right (3 * ((q + 1) * (r + 1))) hle'
      linarith
    have hge37 : ∀ u : ℕ, u.Prime → u % 3 = 1 → u % 4 = 1 → u ≠ 13 → 37 ≤ u := fun u hu h3 h4 h13 => by
      have := hu.two_le
      by_contra hlt
      have : u = 25 := by omega
      subst this; norm_num at hu
    by_cases hq13eq : q = 13
    · subst hq13eq; omega
    · by_cases hr13eq : r = 13
      · subst hr13eq; omega
      · have hq37 := hge37 q (hY q (Finset.mem_sdiff.mp hqZ).1).1 hq13.2 hqmod4 hq13eq
        have hr37 := hge37 r (hY r (Finset.mem_sdiff.mp hrZ).1).1 hr13.2 hrmod4 hr13eq
        nlinarith

lemma three_mem_of_five_mem {a e j d : ℕ} {X Y : Finset ℕ}
    (hX : ∀ p ∈ X, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (hY : ∀ p ∈ Y, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (EX : (2 ^ a + 1) * (∏ p ∈ X, (p + 1)) = 2 ^ (a - d) * 257 ^ j * (∏ p ∈ X, p))
    (EY : (257 ^ e + 1) * (∏ p ∈ Y, (p + 1)) = 2 ^ (d + 1) * 257 ^ (e - j) * (∏ p ∈ Y, p)) :
    (5 ∈ X → 3 ∈ X) ∧ (5 ∈ Y → 3 ∈ Y) := by
  have hnot3 : ∀ (m k : ℕ), ¬ 3 ∣ 2 ^ m * 257 ^ k := fun m k hd => by
    rcases Nat.prime_three.dvd_mul.mp hd with h2 | h257
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
        (Nat.prime_three.dvd_of_dvd_pow h2)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (by norm_num : Nat.Prime 257)).mp
        (Nat.prime_three.dvd_of_dvd_pow h257)
      omega
  constructor
  · intro h5X
    have h3dvd : 3 ∣ 2 ^ (a - d) * 257 ^ j * ∏ p ∈ X, p := by
      rw [← EX]
      exact ((by decide : 3 ∣ 5 + 1).trans (Finset.dvd_prod_of_mem (fun p => p + 1) h5X)).mul_left _
    have h3prod := (Nat.prime_three.dvd_mul.mp h3dvd).resolve_left (hnot3 (a - d) j)
    obtain ⟨p, hpX, h3p⟩ := Nat.prime_three.prime.exists_mem_finset_dvd h3prod
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hX p hpX).1).mp h3p
    rwa [this]
  · intro h5Y
    have h3dvd : 3 ∣ 2 ^ (d + 1) * 257 ^ (e - j) * ∏ p ∈ Y, p := by
      rw [← EY]
      exact ((by decide : 3 ∣ 5 + 1).trans (Finset.dvd_prod_of_mem (fun p => p + 1) h5Y)).mul_left _
    have h3prod := (Nat.prime_three.dvd_mul.mp h3dvd).resolve_left (hnot3 (d + 1) (e - j))
    obtain ⟨p, hpY, h3p⟩ := Nat.prime_three.prime.exists_mem_finset_dvd h3prod
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hY p hpY).1).mp h3p
    rwa [this]

lemma supplier_of_five {a e j d : ℕ} {X Y : Finset ℕ}
    (ha : a % 16 = 8) (h4e : 4 ∣ e)
    (hX : ∀ p ∈ X, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (hY : ∀ p ∈ Y, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (hX3 : ∀ p ∈ X, p ≠ 5 → p % 3 ≠ 2)
    (hY3 : ∀ p ∈ Y, p ≠ 5 → p % 3 ≠ 2)
    (EX : (2 ^ a + 1) * (∏ p ∈ X, (p + 1)) = 2 ^ (a - d) * 257 ^ j * (∏ p ∈ X, p))
    (EY : (257 ^ e + 1) * (∏ p ∈ Y, (p + 1)) = 2 ^ (d + 1) * 257 ^ (e - j) * (∏ p ∈ Y, p)) :
    (5 ∈ X → ∃ p5 ∈ X, p5 % 30 = 19) ∧ (5 ∈ Y → ∃ p5 ∈ Y, p5 % 30 = 19) := by
  have hp5 : Nat.Prime 5 := by norm_num
  have mod30 : ∀ p : ℕ, p.Prime → p ≠ 2 → (p ≠ 5 → p % 3 ≠ 2) → 5 ∣ p + 1 → p % 30 = 19 := by
    intro p hp hp2 h3 h5p
    have hp5ne : p ≠ 5 := by rintro rfl; omega
    have hp3ne : p ≠ 3 := by rintro rfl; omega
    have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have hmod3ne2 := h3 hp5ne
    have hmod3ne0 : p % 3 ≠ 0 := fun h0 =>
      hp3ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    omega
  constructor
  · intro h5X
    have h5lhs : 5 ∣ (2 ^ a + 1) * ∏ p ∈ X, (p + 1) := by
      rw [EX]; exact (Finset.dvd_prod_of_mem (fun p => p) h5X).mul_left _
    have hnot5a : ¬ 5 ∣ 2 ^ a + 1 := by
      obtain ⟨u, hu⟩ : 4 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
      have : (2 ^ a + 1) % 5 = 2 := by
        rw [hu, pow_mul, Nat.add_mod, Nat.pow_mod, show 2 ^ 4 % 5 = 1 by decide, one_pow]
        norm_num
      omega
    have h5prod := (hp5.dvd_mul.mp h5lhs).resolve_left hnot5a
    obtain ⟨p5, hp5X, h5p⟩ := hp5.prime.exists_mem_finset_dvd h5prod
    exact ⟨p5, hp5X, mod30 p5 (hX p5 hp5X).1 (hX p5 hp5X).2.1 (hX3 p5 hp5X) h5p⟩
  · intro h5Y
    have h5lhs : 5 ∣ (257 ^ e + 1) * ∏ p ∈ Y, (p + 1) := by
      rw [EY]; exact (Finset.dvd_prod_of_mem (fun p => p) h5Y).mul_left _
    have hnot5e : ¬ 5 ∣ 257 ^ e + 1 := by
      obtain ⟨u, hu⟩ := h4e
      have : (257 ^ e + 1) % 5 = 2 := by
        rw [hu, pow_mul, Nat.add_mod, Nat.pow_mod, show 257 ^ 4 % 5 = 1 by decide, one_pow]
        norm_num
      omega
    have h5prod := (hp5.dvd_mul.mp h5lhs).resolve_left hnot5e
    obtain ⟨p5, hp5Y, h5p⟩ := hp5.prime.exists_mem_finset_dvd h5prod
    exact ⟨p5, hp5Y, mod30 p5 (hY p5 hp5Y).1 (hY p5 hp5Y).2.1 (hY3 p5 hp5Y) h5p⟩

-- Section 4. Monotone (257/256)^j window lemmas and rational ratio bounds.

lemma pow257_lt_of_le {j k num den : ℕ} (hjk : j ≤ k)
    (hk : 257 ^ k * den < num * 256 ^ k) : 257 ^ j * den < num * 256 ^ j := by
  apply Nat.lt_of_mul_lt_mul_right (a := 256 ^ (k - j))
  have h1 : 257 ^ j * den * 256 ^ (k - j) ≤ 257 ^ k * den := by
    have hle : 256 ^ (k - j) ≤ 257 ^ (k - j) := Nat.pow_le_pow_left (by decide) _
    have hpow : 257 ^ j * 257 ^ (k - j) = 257 ^ k := by rw [← pow_add, Nat.add_sub_of_le hjk]
    calc
      257 ^ j * den * 256 ^ (k - j) = (257 ^ j * 256 ^ (k - j)) * den := by ring
      _ ≤ (257 ^ j * 257 ^ (k - j)) * den := Nat.mul_le_mul_right den (Nat.mul_le_mul_left _ hle)
      _ = 257 ^ k * den := by rw [hpow]
  have h2 : num * 256 ^ j * 256 ^ (k - j) = num * 256 ^ k := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hjk]
  omega

lemma pow257_gt_of_ge {j k num den : ℕ} (hkj : k ≤ j)
    (hk : num * 256 ^ k < 257 ^ k * den) : num * 256 ^ j < 257 ^ j * den := by
  have hpow1 : 256 ^ k * 256 ^ (j - k) = 256 ^ j := by rw [← pow_add, Nat.add_sub_of_le hkj]
  have hpow2 : 257 ^ k * 257 ^ (j - k) = 257 ^ j := by rw [← pow_add, Nat.add_sub_of_le hkj]
  have hle : 256 ^ (j - k) ≤ 257 ^ (j - k) := Nat.pow_le_pow_left (by decide) _
  calc
    num * 256 ^ j = (num * 256 ^ k) * 256 ^ (j - k) := by rw [← hpow1]; ring
    _ < (257 ^ k * den) * 256 ^ (j - k) := Nat.mul_lt_mul_of_pos_right hk (by positivity)
    _ ≤ (257 ^ k * den) * 257 ^ (j - k) := Nat.mul_le_mul_left _ hle
    _ = 257 ^ j * den := by rw [← hpow2]; ring

lemma log2_257_pow_of_le_177 {j : ℕ} (hj : j ≤ 177) : (257 ^ j).log2 = 8 * j := by
  have hge : 2 ^ (8 * j) ≤ 257 ^ j := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) j
  have hlt : 257 ^ j < 2 ^ (8 * j + 1) := by
    have h177 : 257 ^ 177 * 1 < 2 * 256 ^ 177 := by norm_num
    have h := pow257_lt_of_le hj h177
    rw [mul_one] at h
    have h2 : 2 ^ (8 * j + 1) = 2 * 256 ^ j := by
      rw [pow_succ', pow_mul]; norm_num
    rwa [h2]
  have h1 := (Nat.le_log2 (by positivity)).mpr hge
  have h2 := (Nat.log2_lt (by positivity)).mpr hlt
  omega

lemma prod_ratio_lt_X {a j d : ℕ} {X : Finset ℕ}
    (hda : d ≤ a) (hX : ∀ p ∈ X, 0 < p)
    (EX : (2 ^ a + 1) * (∏ p ∈ X, (p + 1)) = 2 ^ (a - d) * 257 ^ j * (∏ p ∈ X, p)) :
    ∏ p ∈ X, (((p : ℚ) + 1) / (p : ℚ)) < (257 : ℚ) ^ j / (2 : ℚ) ^ d := by
  have hPX : (0 : ℚ) < ∏ p ∈ X, (p : ℚ) := Finset.prod_pos fun p hp => Nat.cast_pos.mpr (hX p hp)
  have hEXq : ((2 : ℚ) ^ a + 1) * (∏ p ∈ X, ((p : ℚ) + 1)) =
      (2 : ℚ) ^ (a - d) * (257 : ℚ) ^ j * (∏ p ∈ X, (p : ℚ)) := by
    have h := congrArg (Nat.cast (R := ℚ)) EX
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_prod, Nat.cast_ofNat,
      Nat.cast_one] using h
  have hprod_eq : ∏ p ∈ X, (((p : ℚ) + 1) / (p : ℚ)) =
      (∏ p ∈ X, ((p : ℚ) + 1)) / (∏ p ∈ X, (p : ℚ)) := by
    rw [Finset.prod_div_distrib]
  rw [hprod_eq, div_lt_div_iff₀ hPX (by positivity)]
  have h2a : (2 : ℚ) ^ a = (2 : ℚ) ^ (a - d) * (2 : ℚ) ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hda]
  have hpos1 : (0 : ℚ) < ∏ p ∈ X, ((p : ℚ) + 1) :=
    Finset.prod_pos fun p _ => by positivity
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ (a - d) := by positivity
  nlinarith

lemma prod_ratio_lt_Y {e j d : ℕ} {Y : Finset ℕ}
    (hje : j ≤ e) (hY : ∀ p ∈ Y, 0 < p)
    (EY : (257 ^ e + 1) * (∏ p ∈ Y, (p + 1)) = 2 ^ (d + 1) * 257 ^ (e - j) * (∏ p ∈ Y, p)) :
    ∏ p ∈ Y, (((p : ℚ) + 1) / (p : ℚ)) < (2 : ℚ) ^ (d + 1) / (257 : ℚ) ^ j := by
  have hPY : (0 : ℚ) < ∏ p ∈ Y, (p : ℚ) := Finset.prod_pos fun p hp => Nat.cast_pos.mpr (hY p hp)
  have hEYq : ((257 : ℚ) ^ e + 1) * (∏ p ∈ Y, ((p : ℚ) + 1)) =
      (2 : ℚ) ^ (d + 1) * (257 : ℚ) ^ (e - j) * (∏ p ∈ Y, (p : ℚ)) := by
    have h := congrArg (Nat.cast (R := ℚ)) EY
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_prod, Nat.cast_ofNat,
      Nat.cast_one] using h
  have hprod_eq : ∏ p ∈ Y, (((p : ℚ) + 1) / (p : ℚ)) =
      (∏ p ∈ Y, ((p : ℚ) + 1)) / (∏ p ∈ Y, (p : ℚ)) := by
    rw [Finset.prod_div_distrib]
  rw [hprod_eq, div_lt_div_iff₀ hPY (by positivity)]
  have h257e : (257 : ℚ) ^ e = (257 : ℚ) ^ (e - j) * (257 : ℚ) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hje]
  have hpos1 : (0 : ℚ) < ∏ p ∈ Y, ((p : ℚ) + 1) :=
    Finset.prod_pos fun p _ => by positivity
  have hzpos : (0 : ℚ) < (257 : ℚ) ^ (e - j) := by positivity
  nlinarith

lemma prod_ratio_ge_subset {S T : Finset ℕ} (hsub : S ⊆ T) (hT : ∀ p ∈ T, 0 < p) :
    ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) ≤ ∏ p ∈ T, (((p : ℚ) + 1) / (p : ℚ)) := by
  rw [← Finset.prod_sdiff hsub]
  have h1 : ∀ U : Finset ℕ, (∀ p ∈ U, 0 < p) → (1 : ℚ) ≤ ∏ p ∈ U, (((p : ℚ) + 1) / (p : ℚ)) := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; simp
    | @insert q U hq ih =>
      intro hU
      rw [Finset.prod_insert hq]
      have hq0 : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr (hU q (Finset.mem_insert_self q U))
      have hq1 : (1 : ℚ) ≤ ((q : ℚ) + 1) / (q : ℚ) := by rw [one_le_div hq0]; linarith
      have hU1 := ih fun p hp => hU p (Finset.mem_insert_of_mem hp)
      nlinarith
  have hdiff := h1 (T \ S) fun p hp => hT p (Finset.mem_sdiff.mp hp).1
  have hS0 : (0 : ℚ) ≤ ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) :=
    Finset.prod_nonneg fun p hp => by
      have hp0 : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (hT p (hsub hp))
      positivity
  nlinarith

-- Section 5. Main theorem splitting exhaustively on ({3, 5} in X vs Y) x (7 in X vs Y).

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R2.H2 := by
  rintro ⟨B1, hB1⟩ ⟨B2, hB2⟩ ⟨B3, hB3⟩ ⟨B4, hB4⟩
  refine ⟨fun q => max (max (B1 q) (B2 q)) (max (B3 q) (B4 q)), ?_⟩
  intro n hn hs ha he h8 h12
  have h5 : 5 ∣ n := five_dvd_of_gt_eight hn hs ha h8
  have h3 : 3 ∣ n := three_dvd_of_five hn hs h5
  have h7 : 7 ∣ n := seven_dvd_of_five hn hs ha h8 h5
  have hno257 : ¬ 257 ∣ padicValNat 2 n := not_dvd_257_a hn hs ha h5
  obtain ⟨h1024, hk_sieve⟩ := kernel_2adic_sieve hn hs he h5
  have hd_sieve := odd_a_sieve hn hs ha h5 h12
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hepos : 0 < n.factorization 257 := hz.factorization_pos_of_dvd hn.2.ne' hzn
  obtain ⟨hP0, balance⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩) (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  set a := padicValNat 2 n
  set e := n.factorization 257
  set P := (n.primeFactors.erase 2).filter (fun r => r ≠ 257)
  have hPeq : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) = P := by
    ext r; simp [P]
  rw [hPeq, add_comm 1 (257 ^ e)] at balance
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257 := fun p hp => by
    obtain ⟨h1, hz'⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1, hz'⟩
  obtain ⟨X, hXP, i, j, i', j', EX0, EY0, hi, hj⟩ := source_allocation hP balance
  set Y := P \ X
  have hdisj : Disjoint X Y := Finset.disjoint_sdiff
  have hunion : X ∪ Y = P := Finset.union_sdiff_of_subset hXP
  have hX : ∀ p ∈ X, p.Prime ∧ p ≠ 2 ∧ p ≠ 257 := fun p hp => hP p (hXP hp)
  have hY : ∀ p ∈ Y, p.Prime ∧ p ≠ 2 ∧ p ≠ 257 := fun p hp => hP p (Finset.mem_sdiff.mp hp).1
  have hX3 : ∀ p ∈ X, p ≠ 5 → p % 3 ≠ 2 := fun p hp => mod3_ne_two_of_ne_five hn hs h5 (hXP hp)
  have hY3 : ∀ p ∈ Y, p ≠ 5 → p % 3 ≠ 2 := fun p hp =>
    mod3_ne_two_of_ne_five hn hs h5 (Finset.mem_sdiff.mp hp).1
  obtain ⟨hj1, hje, hi'eq, hieq, h8jd, hda, hfvX, hfvY⟩ :=
    log2_and_ledgers ha hno257 hepos hX hY hi hj EX0 EY0
  set d := (257 ^ j).log2
  have EX : (2 ^ a + 1) * (∏ p ∈ X, (p + 1)) = 2 ^ (a - d) * 257 ^ j * (∏ p ∈ X, p) := by
    rw [hieq] at EX0; exact EX0
  have EY : (257 ^ e + 1) * (∏ p ∈ Y, (p + 1)) = 2 ^ (d + 1) * 257 ^ (e - j) * (∏ p ∈ Y, p) := by
    have hj'eq : j' = e - j := by omega
    rw [hi'eq, hj'eq] at EY0; exact EY0
  have h3P : 3 ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn.2.ne'⟩⟩, by decide⟩
  have h5P : 5 ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn.2.ne'⟩⟩, by decide⟩
  have h7P : 7 ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, h7, hn.2.ne'⟩⟩, by decide⟩
  have hj2 : 2 ≤ j := by
    by_contra hjlt
    have hj_eq : j = 1 := by omega
    have hd8 : d = 8 := by
      have := log2_257_pow_of_le_177 (by omega : j ≤ 177)
      omega
    have he2 : 2 ≤ e := by omega
    have EX1 : (2 ^ a + 1) * (∏ p ∈ X, (p + 1)) = 2 ^ (a - 8) * 257 * (∏ p ∈ X, p) := by
      simpa only [hj_eq, hd8, pow_one] using EX
    have EY1 : (257 ^ e + 1) * (∏ p ∈ Y, (p + 1)) = 2 ^ 9 * 257 ^ (e - 1) * (∏ p ∈ Y, p) := by
      simpa only [hj_eq, hd8] using EY
    exact j_ne_one he2 he (by omega) hX hY hY3 (hunion.symm ▸ h3P) (hunion.symm ▸ h5P)
      (hunion.symm ▸ h7P) EX1 EY1
  obtain ⟨h3of5X, h3of5Y⟩ := three_mem_of_five_mem hX hY EX EY
  have h4e : 4 ∣ e := (by decide : 4 ∣ 1024).trans h1024
  obtain ⟨hp5X, hp5Y⟩ := supplier_of_five ha h4e hX hY hX3 hY3 EX EY
  have hratX := prod_ratio_lt_X hda (fun p hp => (hX p hp).1.pos) EX
  have hratY := prod_ratio_lt_Y hje (fun p hp => (hY p hp).1.pos) EY
  have hinv : (2 : ℚ) ^ (d + 1) / (257 : ℚ) ^ j = 2 / ((257 : ℚ) ^ j / (2 : ℚ) ^ d) := by
    rw [pow_succ]; field_simp
  have h5cases : 5 ∈ X ∨ 5 ∈ Y := Finset.mem_union.mp (hunion.symm ▸ h5P)
  have h7cases : 7 ∈ X ∨ 7 ∈ Y := Finset.mem_union.mp (hunion.symm ▸ h7P)
  rcases h5cases with h5X | h5Y
  · have h3X := h3of5X h5X
    have hsup5X := hp5X h5X
    rcases h7cases with h7X | h7Y
    · -- Branch H1: {3, 5, 7} ⊆ X
      have hsub : ({3, 5, 7} : Finset ℕ) ⊆ X := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
      have hge64 : (64 : ℚ) / 35 ≤ ∏ p ∈ X, (((p : ℚ) + 1) / (p : ℚ)) := calc
        (64 : ℚ) / 35 = ∏ p ∈ ({3, 5, 7} : Finset ℕ), (((p : ℚ) + 1) / (p : ℚ)) := by
          rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
          norm_num
        _ ≤ ∏ p ∈ X, (((p : ℚ) + 1) / (p : ℚ)) := prod_ratio_ge_subset hsub (fun p hp => (hX p hp).1.pos)
      have hratio : (64 : ℚ) / 35 < (257 : ℚ) ^ j / (2 : ℚ) ^ d := hge64.trans_lt hratX
      have hj155 : 155 ≤ j := by
        by_contra hlt
        have hj154 : j ≤ 154 := by omega
        have hd8j : d = 8 * j := log2_257_pow_of_le_177 (by omega)
        have hnat := pow257_lt_of_le hj154 (by norm_num : 257 ^ 154 * 35 < 64 * 256 ^ 154)
        have hq : (257 : ℚ) ^ j * 35 < 64 * (256 : ℚ) ^ j := by exact_mod_cast hnat
        have h2d : (2 : ℚ) ^ d = (256 : ℚ) ^ j := by rw [hd8j, pow_mul]; norm_num
        rw [h2d, div_lt_div_iff₀ (by norm_num) (by positivity)] at hratio
        linarith
      have ha1240 : 1240 ≤ a := by omega
      have hYlt : ∏ p ∈ Y, (((p : ℚ) + 1) / (p : ℚ)) < 35 / 32 := by
        apply hratY.trans
        rw [hinv]
        have hpos : (0 : ℚ) < (257 : ℚ) ^ j / (2 : ℚ) ^ d := by positivity
        rw [div_lt_div_iff₀ hpos (by norm_num)]
        linarith
      exact (hB1 n hn hs ha hno257 h1024 hk_sieve hd_sieve X Y j hdisj hunion hX3 hY3
        hj155 hje h8jd hda ha1240 EX EY hfvX hfvY h3X h5X h7X hsup5X hratio hYlt).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · -- Branch H2: {3, 5} ⊆ X, 7 ∈ Y
      have hsubX : ({3, 5} : Finset ℕ) ⊆ X := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> assumption
      have hge85 : (8 : ℚ) / 5 ≤ ∏ p ∈ X, (((p : ℚ) + 1) / (p : ℚ)) := calc
        (8 : ℚ) / 5 = ∏ p ∈ ({3, 5} : Finset ℕ), (((p : ℚ) + 1) / (p : ℚ)) := by
          rw [Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
        _ ≤ ∏ p ∈ X, (((p : ℚ) + 1) / (p : ℚ)) := prod_ratio_ge_subset hsubX (fun p hp => (hX p hp).1.pos)
      have hlo : (8 : ℚ) / 5 < (257 : ℚ) ^ j / (2 : ℚ) ^ d := hge85.trans_lt hratX
      have hsubY : ({7} : Finset ℕ) ⊆ Y := Finset.singleton_subset_iff.mpr h7Y
      have hge87 : (8 : ℚ) / 7 ≤ ∏ p ∈ Y, (((p : ℚ) + 1) / (p : ℚ)) := calc
        (8 : ℚ) / 7 = ∏ p ∈ ({7} : Finset ℕ), (((p : ℚ) + 1) / (p : ℚ)) := by
          rw [Finset.prod_singleton]; norm_num
        _ ≤ ∏ p ∈ Y, (((p : ℚ) + 1) / (p : ℚ)) := prod_ratio_ge_subset hsubY (fun p hp => (hY p hp).1.pos)
      have hhi : (257 : ℚ) ^ j / (2 : ℚ) ^ d < 7 / 4 := by
        have hY87 : (8 : ℚ) / 7 < 2 / ((257 : ℚ) ^ j / (2 : ℚ) ^ d) := hinv ▸ hge87.trans_lt hratY
        have hpos : (0 : ℚ) < (257 : ℚ) ^ j / (2 : ℚ) ^ d := by positivity
        rw [div_lt_div_iff₀ (by norm_num) hpos] at hY87
        linarith
      have hjwin : (121 ≤ j ∧ j ≤ 143) ∨ 178 ≤ j := by
        by_cases hj178 : 178 ≤ j
        · exact Or.inr hj178
        left
        have hd8j : d = 8 * j := log2_257_pow_of_le_177 (by omega)
        have h2d : (2 : ℚ) ^ d = (256 : ℚ) ^ j := by rw [hd8j, pow_mul]; norm_num
        constructor
        · by_contra hlt
          have hnat := pow257_lt_of_le (by omega : j ≤ 120) (by norm_num : 257 ^ 120 * 5 < 8 * 256 ^ 120)
          have hq : (257 : ℚ) ^ j * 5 < 8 * (256 : ℚ) ^ j := by exact_mod_cast hnat
          rw [h2d, div_lt_div_iff₀ (by norm_num) (by positivity)] at hlo
          linarith
        · by_contra hgt
          have hnat := pow257_gt_of_ge (by omega : 144 ≤ j) (by norm_num : 7 * 256 ^ 144 < 257 ^ 144 * 4)
          have hq : 7 * (256 : ℚ) ^ j < (257 : ℚ) ^ j * 4 := by exact_mod_cast hnat
          rw [h2d, div_lt_div_iff₀ (by positivity) (by norm_num)] at hhi
          linarith
      have ha968 : 968 ≤ a := by omega
      exact (hB2 n hn hs ha hno257 h1024 hk_sieve hd_sieve X Y j hdisj hunion hX3 hY3
        hjwin hje h8jd hda ha968 EX EY hfvX hfvY h3X h5X h7Y hsup5X hlo hhi).trans
        ((le_max_right _ _).trans (le_max_left _ _))
  · have h3Y := h3of5Y h5Y
    have hsup5Y := hp5Y h5Y
    rcases h7cases with h7X | h7Y
    · -- Branch H3: 7 ∈ X, {3, 5} ⊆ Y
      have hsubX : ({7} : Finset ℕ) ⊆ X := Finset.singleton_subset_iff.mpr h7X
      have hge87 : (8 : ℚ) / 7 ≤ ∏ p ∈ X, (((p : ℚ) + 1) / (p : ℚ)) := calc
        (8 : ℚ) / 7 = ∏ p ∈ ({7} : Finset ℕ), (((p : ℚ) + 1) / (p : ℚ)) := by
          rw [Finset.prod_singleton]; norm_num
        _ ≤ ∏ p ∈ X, (((p : ℚ) + 1) / (p : ℚ)) := prod_ratio_ge_subset hsubX (fun p hp => (hX p hp).1.pos)
      have hlo : (8 : ℚ) / 7 < (257 : ℚ) ^ j / (2 : ℚ) ^ d := hge87.trans_lt hratX
      have hsubY : ({3, 5} : Finset ℕ) ⊆ Y := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> assumption
      have hge85 : (8 : ℚ) / 5 ≤ ∏ p ∈ Y, (((p : ℚ) + 1) / (p : ℚ)) := calc
        (8 : ℚ) / 5 = ∏ p ∈ ({3, 5} : Finset ℕ), (((p : ℚ) + 1) / (p : ℚ)) := by
          rw [Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
        _ ≤ ∏ p ∈ Y, (((p : ℚ) + 1) / (p : ℚ)) := prod_ratio_ge_subset hsubY (fun p hp => (hY p hp).1.pos)
      have hhi : (257 : ℚ) ^ j / (2 : ℚ) ^ d < 5 / 4 := by
        have hY85 : (8 : ℚ) / 5 < 2 / ((257 : ℚ) ^ j / (2 : ℚ) ^ d) := hinv ▸ hge85.trans_lt hratY
        have hpos : (0 : ℚ) < (257 : ℚ) ^ j / (2 : ℚ) ^ d := by positivity
        rw [div_lt_div_iff₀ (by norm_num) hpos] at hY85
        linarith
      have hjwin : (35 ≤ j ∧ j ≤ 57) ∨ 178 ≤ j := by
        by_cases hj178 : 178 ≤ j
        · exact Or.inr hj178
        left
        have hd8j : d = 8 * j := log2_257_pow_of_le_177 (by omega)
        have h2d : (2 : ℚ) ^ d = (256 : ℚ) ^ j := by rw [hd8j, pow_mul]; norm_num
        constructor
        · by_contra hlt
          have hnat := pow257_lt_of_le (by omega : j ≤ 34) (by norm_num : 257 ^ 34 * 7 < 8 * 256 ^ 34)
          have hq : (257 : ℚ) ^ j * 7 < 8 * (256 : ℚ) ^ j := by exact_mod_cast hnat
          rw [h2d, div_lt_div_iff₀ (by norm_num) (by positivity)] at hlo
          linarith
        · by_contra hgt
          have hnat := pow257_gt_of_ge (by omega : 58 ≤ j) (by norm_num : 5 * 256 ^ 58 < 257 ^ 58 * 4)
          have hq : 5 * (256 : ℚ) ^ j < (257 : ℚ) ^ j * 4 := by exact_mod_cast hnat
          rw [h2d, div_lt_div_iff₀ (by positivity) (by norm_num)] at hhi
          linarith
      have ha280 : 280 ≤ a := by omega
      exact (hB3 n hn hs ha hno257 h1024 hk_sieve hd_sieve X Y j hdisj hunion hX3 hY3
        hjwin hje h8jd hda ha280 EX EY hfvX hfvY h7X h3Y h5Y hsup5Y hlo hhi).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · -- Branch H4: {3, 5, 7} ⊆ Y
      have hsubY : ({3, 5, 7} : Finset ℕ) ⊆ Y := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
      have hge64 : (64 : ℚ) / 35 ≤ ∏ p ∈ Y, (((p : ℚ) + 1) / (p : ℚ)) := calc
        (64 : ℚ) / 35 = ∏ p ∈ ({3, 5, 7} : Finset ℕ), (((p : ℚ) + 1) / (p : ℚ)) := by
          rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
          norm_num
        _ ≤ ∏ p ∈ Y, (((p : ℚ) + 1) / (p : ℚ)) := prod_ratio_ge_subset hsubY (fun p hp => (hY p hp).1.pos)
      have hhi : (257 : ℚ) ^ j / (2 : ℚ) ^ d < 35 / 32 := by
        have hY64 : (64 : ℚ) / 35 < 2 / ((257 : ℚ) ^ j / (2 : ℚ) ^ d) := hinv ▸ hge64.trans_lt hratY
        have hpos : (0 : ℚ) < (257 : ℚ) ^ j / (2 : ℚ) ^ d := by positivity
        rw [div_lt_div_iff₀ (by norm_num) hpos] at hY64
        linarith
      have hXlt : ∏ p ∈ X, (((p : ℚ) + 1) / (p : ℚ)) < 35 / 32 := hratX.trans hhi
      have hjwin : (2 ≤ j ∧ j ≤ 22) ∨ 178 ≤ j := by
        by_cases hj178 : 178 ≤ j
        · exact Or.inr hj178
        left
        refine ⟨hj2, ?_⟩
        by_contra hgt
        have hd8j : d = 8 * j := log2_257_pow_of_le_177 (by omega)
        have h2d : (2 : ℚ) ^ d = (256 : ℚ) ^ j := by rw [hd8j, pow_mul]; norm_num
        have hnat := pow257_gt_of_ge (by omega : 23 ≤ j) (by norm_num : 35 * 256 ^ 23 < 257 ^ 23 * 32)
        have hq : 35 * (256 : ℚ) ^ j < (257 : ℚ) ^ j * 32 := by exact_mod_cast hnat
        rw [h2d, div_lt_div_iff₀ (by positivity) (by norm_num)] at hhi
        linarith
      have hex257 : ∃ r ∈ X, 257 ∣ r + 1 := by
        have hsum_pos : 0 < ∑ p ∈ X, (p + 1).factorization 257 := by omega
        obtain ⟨r, hrX, hrpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
        exact ⟨r, hrX, (hz.dvd_iff_one_le_factorization (Nat.add_one_ne_zero r)).mpr
          (Nat.pos_of_ne_zero hrpos)⟩
      exact (hB4 n hn hs ha hno257 h1024 hk_sieve hd_sieve X Y j hdisj hunion hX3 hY3
        hjwin hje h8jd hda EX EY hfvX hfvY h3Y h5Y h7Y hsup5Y hex257 hhi hXlt).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R2_H2_R2
