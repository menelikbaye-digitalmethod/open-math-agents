import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
# Generalized Fermat obstructions in the 1783 branch

A simple prime already has a unique source in the unitary product. The fixed
components at 5, 19, and 223 supply 3, 5, and 7, respectively. A generalized
Fermat factor of the 257-component is impossible if its successor supplies a
second copy of one of these primes, or forces a prime congruent to 2 modulo 3
other than 5 or 257.

We certify enough individual factors to exclude 16 exact two-adic valuations
of the exponent of 257. Eight further seed residues are excluded similarly.
The forced seven-prime product gives a cutoff of 651 for additional simple
primes. The four hypotheses retain the surviving valuation ranges.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1 (base_facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (lower_kill)

def H1 : Prop :=
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
      n.factorization 257 % 32 = 0 →
      padicValNat 2 n % 16 = 8 →
      24 ≤ padicValNat 2 n →
      3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n → 31 ∣ n →
      ¬ 37 ∣ n → ¬ 61 ∣ n → ¬ 127 ∣ n → ¬ 151 ∣ n → 223 ∣ n → 1783 ∣ n →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ n →
        q ∉ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ) → 651 ≤ q) →
      (∀ r ∈ ({163, 173, 191, 193, 211, 223, 227, 229} : Finset ℕ),
        padicValNat 2 n % (16 * r) ≠ 8 * r) →
      n.factorization 257 % 2048 = 1024 →
      padicValNat 2 n ≤ A

def H2 : Prop :=
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
      n.factorization 257 % 32 = 0 →
      padicValNat 2 n % 16 = 8 →
      24 ≤ padicValNat 2 n →
      3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n → 31 ∣ n →
      ¬ 37 ∣ n → ¬ 61 ∣ n → ¬ 127 ∣ n → ¬ 151 ∣ n → 223 ∣ n → 1783 ∣ n →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ n →
        q ∉ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ) → 651 ≤ q) →
      (∀ r ∈ ({163, 173, 191, 193, 211, 223, 227, 229} : Finset ℕ),
        padicValNat 2 n % (16 * r) ≠ 8 * r) →
      n.factorization 257 % 1048576 = 524288 →
      padicValNat 2 n ≤ A

def H3 : Prop :=
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
      n.factorization 257 % 32 = 0 →
      padicValNat 2 n % 16 = 8 →
      24 ≤ padicValNat 2 n →
      3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n → 31 ∣ n →
      ¬ 37 ∣ n → ¬ 61 ∣ n → ¬ 127 ∣ n → ¬ 151 ∣ n → 223 ∣ n → 1783 ∣ n →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ n →
        q ∉ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ) → 651 ≤ q) →
      (∀ r ∈ ({163, 173, 191, 193, 211, 223, 227, 229} : Finset ℕ),
        padicValNat 2 n % (16 * r) ≠ 8 * r) →
      (n.factorization 257 % 8388608 = 4194304 ∨ n.factorization 257 % 16777216 = 8388608) →
      padicValNat 2 n ≤ A

def H4 : Prop :=
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
      n.factorization 257 % 32 = 0 →
      padicValNat 2 n % 16 = 8 →
      24 ≤ padicValNat 2 n →
      3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n → 31 ∣ n →
      ¬ 37 ∣ n → ¬ 61 ∣ n → ¬ 127 ∣ n → ¬ 151 ∣ n → 223 ∣ n → 1783 ∣ n →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ n →
        q ∉ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ) → 651 ≤ q) →
      (∀ r ∈ ({163, 173, 191, 193, 211, 223, 227, 229} : Finset ℕ),
        padicValNat 2 n % (16 * r) ≠ 8 * r) →
      33554432 ∣ n.factorization 257 →
      padicValNat 2 n ≤ A

section
/- The binary modular certificate follows the repeated-squaring method
used in the merged Fermat-supplier reduction of Erdős #1052. -/

private theorem zmod_pow_foldl {m b : ℕ} (bits : List Bool) (acc e : ℕ)
    (h : (b : ZMod m) ^ e = (acc : ZMod m)) :
    (b : ZMod m) ^ (bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) e) =
      (bits.foldl (fun x bit => if bit then (x * x % m) * (b % m) % m else x * x % m) acc : ℕ) := by
  induction bits generalizing acc e with
  | nil => exact h
  | cons bit bits ih =>
    cases bit
    · simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
      apply ih
      rw [two_mul, pow_add, h]
      simp only [ZMod.natCast_mod, Nat.cast_mul]
    · simp only [List.foldl_cons, ↓reduceIte]
      apply ih
      rw [show 2 * e + 1 = e + e + 1 by omega, pow_succ, pow_add, h]
      simp only [ZMod.natCast_mod, Nat.cast_mul]

private theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) :
    ((c : ℕ) : ZMod p) ≠ 1 := fun he =>
  h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using he))

private theorem zmod_pow_chunk {p a e1 r1 e2 r2 : ℕ} (bits : List Bool)
    (h : (a : ZMod p) ^ e1 = (r1 : ZMod p))
    (he : bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) e1 = e2)
    (hr : bits.foldl (fun x bit => if bit then (x * x % p) * (a % p) % p else x * x % p) r1 = r2) :
    (a : ZMod p) ^ e2 = (r2 : ZMod p) := by
  have hd := zmod_pow_foldl bits r1 e1 h
  rwa [he, hr] at hd

private theorem squareResidue_spec (p b k : ℕ) :
    ((Nat.rec (b % p) (fun _ r : ℕ => r ^ 2 % p) k : ℕ) : ZMod p) =
      (b : ZMod p) ^ (2 ^ k : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    change (((Nat.rec (b % p) (fun _ r : ℕ => r ^ 2 % p) k : ℕ) ^ 2 % p : ℕ) : ZMod p) = _
    rw [ZMod.natCast_mod, Nat.cast_pow, ih, pow_succ (2 : ℕ), pow_mul]

private theorem square_power_dvd {p k : ℕ}
    (h : Nat.rec ((257 : ℕ) % p) (fun _ r : ℕ => r ^ 2 % p) k + 1 = p) :
    p ∣ 257 ^ (2 ^ k : ℕ) + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  change ((257 : ℕ) : ZMod p) ^ (2 ^ k : ℕ) + 1 = 0
  rw [← squareResidue_spec p 257 k, ← Nat.cast_one, ← Nat.cast_add, h, ZMod.natCast_self]

private theorem lift_half_order {b d e q : ℕ} (hr : e % (2 * d) = d) (hq : q ∣ b ^ d + 1) :
    q ∣ b ^ e + 1 := by
  have he : e = d * (2 * (e / (2 * d)) + 1) := by
    have hh := Nat.div_add_mod e (2 * d)
    rw [hr] at hh
    nlinarith only [hh]
  have ht := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1
    (n := 2 * (e / (2 * d)) + 1) ⟨_, rfl⟩
  rw [one_pow, ← pow_mul, ← he] at ht
  exact hq.trans ht

private theorem next_residue {e d : ℕ} (hd : d ∣ e) :
    e % (2 * d) = d ∨ 2 * d ∣ e := by
  obtain ⟨t, ht⟩ := hd
  have hsplit : e = (2 * d) * (t / 2) + (t % 2) * d := calc
    e = d * t := ht
    _ = d * (t % 2 + 2 * (t / 2)) := congrArg (d * ·) (Nat.mod_add_div t 2).symm
    _ = _ := by ring
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · exact Or.inr ⟨t / 2, by simpa [h] using hsplit⟩
  · left
    by_cases hz : d = 0
    · simp [hz, ht]
    rw [h, one_mul, add_comm] at hsplit
    rw [hsplit, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

private theorem bump_residue {e d : ℕ} (hd : d ∣ e) (hx : e % (2 * d) ≠ d) :
    2 * d ∣ e :=
  (next_residue hd).resolve_left hx

private theorem support_cutoff {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hbase : ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ) ⊆ P)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    {q : ℕ} (hq : q ∈ P) (hnew : q ∉ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ)) : 651 ≤ q := by
  by_contra! hsmall
  apply lower_kill hP (by norm_num : Nat.Prime 257) E (Finset.insert_subset hq hbase)
  rw [Finset.prod_insert hnew]
  have hconst : (∏ p ∈ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ), (1 + 1 / (p : ℚ))) =
      (4 / 3) * (6 / 5) * (8 / 7) * (20 / 19) * (32 / 31) * (224 / 223) * (1784 / 1783) := by
    norm_num [Finset.prod_insert]
  rw [hconst]
  have hp : (0 : ℚ) < q := by exact_mod_cast (hP q hq).1.pos
  have hqmax : (q : ℚ) ≤ 650 := by exact_mod_cast Nat.le_of_lt_succ hsmall
  have hw := one_div_le_one_div_of_le hp hqmax
  calc
    (2 : ℚ) ≤ (1 + 1 / 650) *
        ((4 / 3) * (6 / 5) * (8 / 7) * (20 / 19) * (32 / 31) * (224 / 223) * (1784 / 1783)) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add_right hw 1) (by norm_num)


private theorem prime_1087 : Nat.Prime 1087 := by
  refine lucas_primality 1087 (3 : ZMod 1087) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 1087) (a := 3)
      (e1 := 0) (e2 := 1086) (r1 := 1) (r2 := 1)
      [true, false, false, false, false, true, true, true, true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 1087 - 1 = 2 * 3 * 181 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1087 - 1) / 181 = 6 by norm_num]
      have proof0 := zmod_pow_chunk (p := 1087) (a := 3)
        (e1 := 0) (e2 := 6) (r1 := 1) (r2 := 729)
        [true, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 1087) ^ 6 = ((729 : ℕ) : ZMod 1087) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1087 - 1) / 3 = 362 by norm_num]
      have proof0 := zmod_pow_chunk (p := 1087) (a := 3)
        (e1 := 0) (e2 := 362) (r1 := 1) (r2 := 829)
        [true, false, true, true, false, true, false, true, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 1087) ^ 362 = ((829 : ℕ) : ZMod 1087) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
    subst q
    rw [show (1087 - 1) / 2 = 543 by norm_num]
    have proof0 := zmod_pow_chunk (p := 1087) (a := 3)
      (e1 := 0) (e2 := 543) (r1 := 1) (r2 := 1086)
      [true, false, false, false, false, true, true, true, true, true] (by simp) (by decide +kernel) (by decide +kernel)
    have hpow : (3 : ZMod 1087) ^ 543 = ((1086 : ℕ) : ZMod 1087) := by
      simpa using proof0
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_124665857 : Nat.Prime 124665857 := by
  refine lucas_primality 124665857 (3 : ZMod 124665857) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 124665857) (a := 3)
      (e1 := 0) (e2 := 3895808) (r1 := 1) (r2 := 59164380)
      [true, true, true, false, true, true, false, true, true, true, false, false, true, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 124665857) (a := 3)
      (e1 := 3895808) (e2 := 124665856) (r1 := 59164380) (r2 := 1)
      [false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 124665857 - 1 = 2^14 * 7 * 1087 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime_1087).mp hlast
      subst q
      rw [show (124665857 - 1) / 1087 = 114688 by norm_num]
      have proof0 := zmod_pow_chunk (p := 124665857) (a := 3)
        (e1 := 0) (e2 := 114688) (r1 := 1) (r2 := 115601097)
        [true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 124665857) ^ 114688 = ((115601097 : ℕ) : ZMod 124665857) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (124665857 - 1) / 7 = 17809408 by norm_num]
      have proof0 := zmod_pow_chunk (p := 124665857) (a := 3)
        (e1 := 0) (e2 := 2226176) (r1 := 1) (r2 := 23522127)
        [true, false, false, false, false, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 124665857) (a := 3)
        (e1 := 2226176) (e2 := 17809408) (r1 := 23522127) (r2 := 65880119)
        [false, false, false] proof0 (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 124665857) ^ 17809408 = ((65880119 : ℕ) : ZMod 124665857) := by
        simpa using proof1
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (124665857 - 1) / 2 = 62332928 by norm_num]
    have proof0 := zmod_pow_chunk (p := 124665857) (a := 3)
      (e1 := 0) (e2 := 3895808) (r1 := 1) (r2 := 59164380)
      [true, true, true, false, true, true, false, true, true, true, false, false, true, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 124665857) (a := 3)
      (e1 := 3895808) (e2 := 62332928) (r1 := 59164380) (r2 := 124665856)
      [false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    have hpow : (3 : ZMod 124665857) ^ 62332928 = ((124665856 : ℕ) : ZMod 124665857) := by
      simpa using proof1
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)


private theorem prime_11272193 : Nat.Prime 11272193 := by
  refine lucas_primality 11272193 (3 : ZMod 11272193) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 11272193) (a := 3)
      (e1 := 0) (e2 := 2818048) (r1 := 1) (r2 := 5570541)
      [true, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 11272193) (a := 3)
      (e1 := 2818048) (e2 := 11272192) (r1 := 5570541) (r2 := 1)
      [false, false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 11272193 - 1 = 2^18 * 43 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (11272193 - 1) / 43 = 262144 by norm_num]
      have proof0 := zmod_pow_chunk (p := 11272193) (a := 3)
        (e1 := 0) (e2 := 262144) (r1 := 1) (r2 := 4413854)
        [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 11272193) ^ 262144 = ((4413854 : ℕ) : ZMod 11272193) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (11272193 - 1) / 2 = 5636096 by norm_num]
    have proof0 := zmod_pow_chunk (p := 11272193) (a := 3)
      (e1 := 0) (e2 := 2818048) (r1 := 1) (r2 := 5570541)
      [true, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 11272193) (a := 3)
      (e1 := 2818048) (e2 := 5636096) (r1 := 5570541) (r2 := 11272192)
      [false] proof0 (by decide +kernel) (by decide +kernel)
    have hpow : (3 : ZMod 11272193) ^ 5636096 = ((11272192 : ℕ) : ZMod 11272193) := by
      simpa using proof1
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)


private theorem prime_409993217 : Nat.Prime 409993217 := by
  refine lucas_primality 409993217 (3 : ZMod 409993217) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 409993217) (a := 3)
      (e1 := 0) (e2 := 3203072) (r1 := 1) (r2 := 256113183)
      [true, true, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 409993217) (a := 3)
      (e1 := 3203072) (e2 := 409993216) (r1 := 256113183) (r2 := 1)
      [false, false, false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 409993217 - 1 = 2^20 * 17 * 23 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (409993217 - 1) / 23 = 17825792 by norm_num]
      have proof0 := zmod_pow_chunk (p := 409993217) (a := 3)
        (e1 := 0) (e2 := 2228224) (r1 := 1) (r2 := 267490691)
        [true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 409993217) (a := 3)
        (e1 := 2228224) (e2 := 17825792) (r1 := 267490691) (r2 := 260109733)
        [false, false, false] proof0 (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 409993217) ^ 17825792 = ((260109733 : ℕ) : ZMod 409993217) := by
        simpa using proof1
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (409993217 - 1) / 17 = 24117248 by norm_num]
      have proof0 := zmod_pow_chunk (p := 409993217) (a := 3)
        (e1 := 0) (e2 := 3014656) (r1 := 1) (r2 := 230085375)
        [true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 409993217) (a := 3)
        (e1 := 3014656) (e2 := 24117248) (r1 := 230085375) (r2 := 117500253)
        [false, false, false] proof0 (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 409993217) ^ 24117248 = ((117500253 : ℕ) : ZMod 409993217) := by
        simpa using proof1
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (409993217 - 1) / 2 = 204996608 by norm_num]
    have proof0 := zmod_pow_chunk (p := 409993217) (a := 3)
      (e1 := 0) (e2 := 3203072) (r1 := 1) (r2 := 256113183)
      [true, true, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 409993217) (a := 3)
      (e1 := 3203072) (e2 := 204996608) (r1 := 256113183) (r2 := 409993216)
      [false, false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    have hpow : (3 : ZMod 409993217) ^ 204996608 = ((409993216 : ℕ) : ZMod 409993217) := by
      simpa using proof1
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)


private theorem prime_26214401 : Nat.Prime 26214401 := by
  refine lucas_primality 26214401 (3 : ZMod 26214401) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 26214401) (a := 3)
      (e1 := 0) (e2 := 3276800) (r1 := 1) (r2 := 18733380)
      [true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 26214401) (a := 3)
      (e1 := 3276800) (e2 := 26214400) (r1 := 18733380) (r2 := 1)
      [false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 26214401 - 1 = 2^20 * 5^2 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (26214401 - 1) / 5 = 5242880 by norm_num]
      have proof0 := zmod_pow_chunk (p := 26214401) (a := 3)
        (e1 := 0) (e2 := 2621440) (r1 := 1) (r2 := 25554340)
        [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 26214401) (a := 3)
        (e1 := 2621440) (e2 := 5242880) (r1 := 25554340) (r2 := 23393502)
        [false] proof0 (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 26214401) ^ 5242880 = ((23393502 : ℕ) : ZMod 26214401) := by
        simpa using proof1
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (26214401 - 1) / 2 = 13107200 by norm_num]
    have proof0 := zmod_pow_chunk (p := 26214401) (a := 3)
      (e1 := 0) (e2 := 3276800) (r1 := 1) (r2 := 18733380)
      [true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 26214401) (a := 3)
      (e1 := 3276800) (e2 := 13107200) (r1 := 18733380) (r2 := 26214400)
      [false, false] proof0 (by decide +kernel) (by decide +kernel)
    have hpow : (3 : ZMod 26214401) ^ 13107200 = ((26214400 : ℕ) : ZMod 26214401) := by
      simpa using proof1
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)


private theorem prime_715128833 : Nat.Prime 715128833 := by
  refine lucas_primality 715128833 (3 : ZMod 715128833) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 715128833) (a := 3)
      (e1 := 0) (e2 := 2793472) (r1 := 1) (r2 := 693967231)
      [true, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 715128833) (a := 3)
      (e1 := 2793472) (e2 := 715128832) (r1 := 693967231) (r2 := 1)
      [false, false, false, false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 715128833 - 1 = 2^21 * 11 * 31 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (715128833 - 1) / 31 = 23068672 by norm_num]
      have proof0 := zmod_pow_chunk (p := 715128833) (a := 3)
        (e1 := 0) (e2 := 2883584) (r1 := 1) (r2 := 222637735)
        [true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 715128833) (a := 3)
        (e1 := 2883584) (e2 := 23068672) (r1 := 222637735) (r2 := 463938621)
        [false, false, false] proof0 (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 715128833) ^ 23068672 = ((463938621 : ℕ) : ZMod 715128833) := by
        simpa using proof1
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (715128833 - 1) / 11 = 65011712 by norm_num]
      have proof0 := zmod_pow_chunk (p := 715128833) (a := 3)
        (e1 := 0) (e2 := 4063232) (r1 := 1) (r2 := 255869599)
        [true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 715128833) (a := 3)
        (e1 := 4063232) (e2 := 65011712) (r1 := 255869599) (r2 := 169511282)
        [false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 715128833) ^ 65011712 = ((169511282 : ℕ) : ZMod 715128833) := by
        simpa using proof1
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (715128833 - 1) / 2 = 357564416 by norm_num]
    have proof0 := zmod_pow_chunk (p := 715128833) (a := 3)
      (e1 := 0) (e2 := 2793472) (r1 := 1) (r2 := 693967231)
      [true, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 715128833) (a := 3)
      (e1 := 2793472) (e2 := 357564416) (r1 := 693967231) (r2 := 715128832)
      [false, false, false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    have hpow : (3 : ZMod 715128833) ^ 357564416 = ((715128832 : ℕ) : ZMod 715128833) := by
      simpa using proof1
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)


private theorem prime_10410262529 : Nat.Prime 10410262529 := by
  refine lucas_primality 10410262529 (3 : ZMod 10410262529) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 10410262529) (a := 3)
      (e1 := 0) (e2 := 2541568) (r1 := 1) (r2 := 3295879013)
      [true, false, false, true, true, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 10410262529) (a := 3)
      (e1 := 2541568) (e2 := 10410262528) (r1 := 3295879013) (r2 := 1)
      [false, false, false, false, false, false, false, false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 10410262529 - 1 = 2^23 * 17 * 73 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (10410262529 - 1) / 73 = 142606336 by norm_num]
      have proof0 := zmod_pow_chunk (p := 10410262529) (a := 3)
        (e1 := 0) (e2 := 2228224) (r1 := 1) (r2 := 9521231961)
        [true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 10410262529) (a := 3)
        (e1 := 2228224) (e2 := 142606336) (r1 := 9521231961) (r2 := 5424597550)
        [false, false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 10410262529) ^ 142606336 = ((5424597550 : ℕ) : ZMod 10410262529) := by
        simpa using proof1
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (10410262529 - 1) / 17 = 612368384 by norm_num]
      have proof0 := zmod_pow_chunk (p := 10410262529) (a := 3)
        (e1 := 0) (e2 := 2392064) (r1 := 1) (r2 := 2005037986)
        [true, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 10410262529) (a := 3)
        (e1 := 2392064) (e2 := 612368384) (r1 := 2005037986) (r2 := 4489174303)
        [false, false, false, false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 10410262529) ^ 612368384 = ((4489174303 : ℕ) : ZMod 10410262529) := by
        simpa using proof1
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (10410262529 - 1) / 2 = 5205131264 by norm_num]
    have proof0 := zmod_pow_chunk (p := 10410262529) (a := 3)
      (e1 := 0) (e2 := 2541568) (r1 := 1) (r2 := 3295879013)
      [true, false, false, true, true, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 10410262529) (a := 3)
      (e1 := 2541568) (e2 := 5205131264) (r1 := 3295879013) (r2 := 10410262528)
      [false, false, false, false, false, false, false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    have hpow : (3 : ZMod 10410262529) ^ 5205131264 = ((10410262528 : ℕ) : ZMod 10410262529) := by
      simpa using proof1
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)


private theorem prime_2717908993 : Nat.Prime 2717908993 := by
  refine lucas_primality 2717908993 (5 : ZMod 2717908993) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 2717908993) (a := 5)
      (e1 := 0) (e2 := 2654208) (r1 := 1) (r2 := 1161277343)
      [true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 2717908993) (a := 5)
      (e1 := 2654208) (e2 := 2717908992) (r1 := 1161277343) (r2 := 1)
      [false, false, false, false, false, false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 2717908993 - 1 = 2^25 * 3^4 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (2717908993 - 1) / 3 = 905969664 by norm_num]
      have proof0 := zmod_pow_chunk (p := 2717908993) (a := 5)
        (e1 := 0) (e2 := 3538944) (r1 := 1) (r2 := 2173377465)
        [true, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 2717908993) (a := 5)
        (e1 := 3538944) (e2 := 905969664) (r1 := 2173377465) (r2 := 863931983)
        [false, false, false, false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
      have hpow : (5 : ZMod 2717908993) ^ 905969664 = ((863931983 : ℕ) : ZMod 2717908993) := by
        simpa using proof1
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (2717908993 - 1) / 2 = 1358954496 by norm_num]
    have proof0 := zmod_pow_chunk (p := 2717908993) (a := 5)
      (e1 := 0) (e2 := 2654208) (r1 := 1) (r2 := 1161277343)
      [true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 2717908993) (a := 5)
      (e1 := 2654208) (e2 := 1358954496) (r1 := 1161277343) (r2 := 2717908992)
      [false, false, false, false, false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    have hpow : (5 : ZMod 2717908993) ^ 1358954496 = ((2717908992 : ℕ) : ZMod 2717908993) := by
      simpa using proof1
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)


set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1.H1 := by
  classical
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩ ⟨A₃, hA₃⟩ ⟨A₄, hA₄⟩
  refine ⟨max A₁ (max A₂ (max A₃ A₄)), ?_⟩
  intro n hn hu he32 ha16 ha24 h3N h5N h7N hn13 h19N h31N
    hn37 hn61 hn127 hn151 h223N h1783N
  let a := padicValNat 2 n
  let e := n.factorization 257
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ))
  have hn0 := hn.2.ne'
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨h257N, hs⟩ := simple_of_unique_repeated hn0 hu
  have h257P := Nat.mem_primeFactors.mpr ⟨hz, h257N, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h257P (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have mem {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq257 : q ≠ 257) (hqd : q ∣ n) :
      q ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqd, hn0⟩⟩, hq257⟩
  have h3P : 3 ∈ P := mem (by norm_num) (by decide) (by decide) h3N
  have h5P : 5 ∈ P := mem (by norm_num) (by decide) (by decide) h5N
  have h7P : 7 ∈ P := mem (by norm_num) (by decide) (by decide) h7N
  have h19P : 19 ∈ P := mem (by norm_num) (by decide) (by decide) h19N
  have h31P : 31 ∈ P := mem (by norm_num) (by decide) (by decide) h31N
  have h223P : 223 ∈ P := mem (by norm_num) (by decide) (by decide) h223N
  have h1783P : 1783 ∈ P := mem (by norm_num) (by decide) (by decide) h1783N
  have hfixed : ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ) ⊆ P := by
    simp [Finset.insert_subset_iff, h3P, h5P, h7P, h19P, h31P, h223P, h1783P]
  have hcut : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ n →
      q ∉ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ) → 651 ≤ q :=
    fun _ hq hq2 hq257 hqd hnew => support_cutoff hP hfixed E (mem hq hq2 hq257 hqd) hnew
  have hK : ∀ q : ℕ, q.Prime → q ∣ 257 ^ e → q ∈ ({257} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨_, seed_mem, _, _, _, _, repeated_mem, _⟩ := facts hP hK E
  obtain ⟨unique_three, unique_five, _, bad, _, _, unique_source⟩ := base_facts hP E h5P h19P
  have from_257 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq257 : q ≠ 257)
      (hd : q ∣ 257 ^ e + 1) : q ∈ P :=
    repeated_mem q hq hq2 (by simpa using hq257) (by simpa only [add_comm] using hd)
  have from_two {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq257 : q ≠ 257)
      (hd : q ∣ 2 ^ a + 1) : q ∈ P := seed_mem q hq hq2 (by simpa using hq257) hd
  have spent_three {q : ℕ} (hq : q ∈ P) (hne : q ≠ 5) (hd : 3 ∣ q + 1) : False :=
    hne (unique_three q hq hd)
  have spent_five {q : ℕ} (hq : q ∈ P) (hne : q ≠ 19) (hd : 5 ∣ q + 1) : False :=
    hne (unique_five q hq hd)
  have spent_seven {q : ℕ} (hq : q ∈ P) (hne : q ≠ 223) (hd : 7 ∣ q + 1) : False :=
    hne (unique_source q hq 223 h223P 7 (by norm_num) (by decide) (by decide) hd (by decide))
  have forbidden_child {q r : ℕ} (hq : q ∈ P) (hr : r.Prime) (hr2 : r ≠ 2)
      (hr257 : r ≠ 257) (hr3 : r % 3 = 2) (hr5 : r ≠ 5) (hd : r ∣ q + 1) : False :=
    bad q hq r hr hr2 hr257 hr3 hr5 hd
  have h5 : e % 64 ≠ 32 := by
    intro hbad
    exact spent_three (from_257 (q := 65537) (by norm_num) (by decide) (by decide)
      (lift_half_order (d := 32) hbad (square_power_dvd (p := 65537) (k := 5) (by decide +kernel)))) (by decide) (by decide)
  have h6 : e % 128 ≠ 64 := by
    intro hbad
    exact spent_seven (from_257 (q := 769) (by norm_num) (by decide) (by decide)
      (lift_half_order (d := 64) hbad (square_power_dvd (p := 769) (k := 6) (by decide +kernel)))) (by decide) (by decide)
  have h7 : e % 256 ≠ 128 := by
    intro hbad
    exact forbidden_child (from_257 (q := 7681) (by norm_num) (by decide) (by decide)
      (lift_half_order (d := 128) hbad (square_power_dvd (p := 7681) (k := 7) (by decide +kernel)))) (r := 23) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8 : e % 512 ≠ 256 := by
    intro hbad
    exact spent_three (from_257 (q := 25601) (by norm_num) (by decide) (by decide)
      (lift_half_order (d := 256) hbad (square_power_dvd (p := 25601) (k := 8) (by decide +kernel)))) (by decide) (by decide)
  have h9 : e % 1024 ≠ 512 := by
    intro hbad
    exact spent_three (from_257 (q := 40961) (by norm_num) (by decide) (by decide)
      (lift_half_order (d := 512) hbad (square_power_dvd (p := 40961) (k := 9) (by decide +kernel)))) (by decide) (by decide)
  have h11 : e % 4096 ≠ 2048 := by
    intro hbad
    exact spent_three (from_257 (q := 114689) (by norm_num) (by decide) (by decide)
      (lift_half_order (d := 2048) hbad (square_power_dvd (p := 114689) (k := 11) (by decide +kernel)))) (by decide) (by decide)
  have h12 : e % 8192 ≠ 4096 := by
    intro hbad
    exact spent_five (from_257 (q := 319489) (by norm_num) (by decide) (by decide)
      (lift_half_order (d := 4096) hbad (square_power_dvd (p := 319489) (k := 12) (by decide +kernel)))) (by decide) (by decide)
  have h13 : e % 16384 ≠ 8192 := by
    intro hbad
    exact spent_three (from_257 (q := 124665857) prime_124665857 (by decide) (by decide)
      (lift_half_order (d := 8192) hbad (square_power_dvd (p := 124665857) (k := 13) (by decide +kernel)))) (by decide) (by decide)
  have h14 : e % 32768 ≠ 16384 := by
    intro hbad
    exact spent_three (from_257 (q := 163841) (by norm_num) (by decide) (by decide)
      (lift_half_order (d := 16384) hbad (square_power_dvd (p := 163841) (k := 14) (by decide +kernel)))) (by decide) (by decide)
  have h15 : e % 65536 ≠ 32768 := by
    intro hbad
    exact spent_three (from_257 (q := 11272193) prime_11272193 (by decide) (by decide)
      (lift_half_order (d := 32768) hbad (square_power_dvd (p := 11272193) (k := 15) (by decide +kernel)))) (by decide) (by decide)
  have h16 : e % 131072 ≠ 65536 := by
    intro hbad
    exact forbidden_child (from_257 (q := 786433) (by norm_num) (by decide) (by decide)
      (lift_half_order (d := 65536) hbad (square_power_dvd (p := 786433) (k := 16) (by decide +kernel)))) (r := 11) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h17 : e % 262144 ≠ 131072 := by
    intro hbad
    exact spent_three (from_257 (q := 409993217) prime_409993217 (by decide) (by decide)
      (lift_half_order (d := 131072) hbad (square_power_dvd (p := 409993217) (k := 17) (by decide +kernel)))) (by decide) (by decide)
  have h18 : e % 524288 ≠ 262144 := by
    intro hbad
    exact spent_three (from_257 (q := 26214401) prime_26214401 (by decide) (by decide)
      (lift_half_order (d := 262144) hbad (square_power_dvd (p := 26214401) (k := 18) (by decide +kernel)))) (by decide) (by decide)
  have h20 : e % 2097152 ≠ 1048576 := by
    intro hbad
    exact spent_three (from_257 (q := 715128833) prime_715128833 (by decide) (by decide)
      (lift_half_order (d := 1048576) hbad (square_power_dvd (p := 715128833) (k := 20) (by decide +kernel)))) (by decide) (by decide)
  have h21 : e % 4194304 ≠ 2097152 := by
    intro hbad
    exact spent_three (from_257 (q := 10410262529) prime_10410262529 (by decide) (by decide)
      (lift_half_order (d := 2097152) hbad (square_power_dvd (p := 10410262529) (k := 21) (by decide +kernel)))) (by decide) (by decide)
  have h24 : e % 33554432 ≠ 16777216 := by
    intro hbad
    exact forbidden_child (from_257 (q := 2717908993) prime_2717908993 (by decide) (by decide)
      (lift_half_order (d := 16777216) hbad (square_power_dvd (p := 2717908993) (k := 24) (by decide +kernel)))) (r := 281) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hseed : ∀ r ∈ ({163, 173, 191, 193, 211, 223, 227, 229} : Finset ℕ),
      a % (16 * r) ≠ 8 * r := by
    intro r hr hbad
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact spent_three (from_two (by norm_num : Nat.Prime 41729) (by decide) (by decide)
        (lift_half_order (d := 1304) hbad (by decide +kernel : 41729 ∣ 2 ^ 1304 + 1))) (by decide) (by decide)
    · exact spent_seven (from_two (by norm_num : Nat.Prime 166081) (by decide) (by decide)
        (lift_half_order (d := 1384) hbad (by decide +kernel : 166081 ∣ 2 ^ 1384 + 1))) (by decide) (by decide)
    · exact spent_three (from_two (by norm_num : Nat.Prime 6113) (by decide) (by decide)
        (lift_half_order (d := 1528) hbad (by decide +kernel : 6113 ∣ 2 ^ 1528 + 1))) (by decide) (by decide)
    · exact spent_seven (from_two (by norm_num : Nat.Prime 37057) (by decide) (by decide)
        (lift_half_order (d := 1544) hbad (by decide +kernel : 37057 ∣ 2 ^ 1544 + 1))) (by decide) (by decide)
    · exact spent_three (from_two (by norm_num : Nat.Prime 94529) (by decide) (by decide)
        (lift_half_order (d := 1688) hbad (by decide +kernel : 94529 ∣ 2 ^ 1688 + 1))) (by decide) (by decide)
    · exact spent_three (from_two (by norm_num : Nat.Prime 784961) (by decide) (by decide)
        (lift_half_order (d := 1784) hbad (by decide +kernel : 784961 ∣ 2 ^ 1784 + 1))) (by decide) (by decide)
    · exact spent_three (from_two (by norm_num : Nat.Prime 50849) (by decide) (by decide)
        (lift_half_order (d := 1816) hbad (by decide +kernel : 50849 ∣ 2 ^ 1816 + 1))) (by decide) (by decide)
    · exact spent_five (from_two (by norm_num : Nat.Prime 43969) (by decide) (by decide)
        (lift_half_order (d := 1832) hbad (by decide +kernel : 43969 ∣ 2 ^ 1832 + 1))) (by decide) (by decide)
  have heCases : e % 2048 = 1024 ∨ e % 1048576 = 524288 ∨
      (e % 8388608 = 4194304 ∨ e % 16777216 = 8388608) ∨ 33554432 ∣ e := by
    have hd32 : 32 ∣ e := Nat.dvd_of_mod_eq_zero he32
    have hd64 : 64 ∣ e := bump_residue hd32 h5
    have hd128 : 128 ∣ e := bump_residue hd64 h6
    have hd256 : 256 ∣ e := bump_residue hd128 h7
    have hd512 : 512 ∣ e := bump_residue hd256 h8
    have hd1024 : 1024 ∣ e := bump_residue hd512 h9
    rcases next_residue hd1024 with h10 | hd2048
    · exact Or.inl h10
    have hd4096 : 4096 ∣ e := bump_residue hd2048 h11
    have hd8192 : 8192 ∣ e := bump_residue hd4096 h12
    have hd16384 : 16384 ∣ e := bump_residue hd8192 h13
    have hd32768 : 32768 ∣ e := bump_residue hd16384 h14
    have hd65536 : 65536 ∣ e := bump_residue hd32768 h15
    have hd131072 : 131072 ∣ e := bump_residue hd65536 h16
    have hd262144 : 262144 ∣ e := bump_residue hd131072 h17
    have hd524288 : 524288 ∣ e := bump_residue hd262144 h18
    rcases next_residue hd524288 with h19 | hd1048576
    · exact Or.inr (Or.inl h19)
    have hd2097152 : 2097152 ∣ e := bump_residue hd1048576 h20
    have hd4194304 : 4194304 ∣ e := bump_residue hd2097152 h21
    rcases next_residue hd4194304 with h22 | hd8388608
    · exact Or.inr (Or.inr (Or.inl (Or.inl h22)))
    rcases next_residue hd8388608 with h23 | hd16777216
    · exact Or.inr (Or.inr (Or.inl (Or.inr h23)))
    exact Or.inr (Or.inr (Or.inr (bump_residue hd16777216 h24)))
  rcases heCases with hc | hc | hc | hc
  · exact (hA₁ n hn hu he32 ha16 ha24 h3N h5N h7N hn13 h19N h31N hn37 hn61 hn127 hn151
      h223N h1783N hcut hseed hc).trans (le_max_left _ _)
  · exact (hA₂ n hn hu he32 ha16 ha24 h3N h5N h7N hn13 h19N h31N hn37 hn61 hn127 hn151
      h223N h1783N hcut hseed hc).trans (le_max_of_le_right (le_max_left _ _))
  · exact (hA₃ n hn hu he32 ha16 ha24 h3N h5N h7N hn13 h19N h31N hn37 hn61 hn127 hn151
      h223N h1783N hcut hseed hc).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  · exact (hA₄ n hn hu he32 ha16 ha24 h3N h5N h7N hn13 h19N h31N hn37 hn61 hn127 hn151
      h223N h1783N hcut hseed hc).trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))


end
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2
