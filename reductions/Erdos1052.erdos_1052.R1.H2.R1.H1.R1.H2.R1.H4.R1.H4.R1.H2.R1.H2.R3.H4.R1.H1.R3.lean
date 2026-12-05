import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
# Three-way prime-forcing, odd-divisor, and 53-adic reduction for the 53-kernel branch (3 | a)

For a unitary perfect number `n` with unique repeated odd prime `53` (`4096 | e := n.factorization 53`),
`a := padicValNat 2 n = 6 mod 12`, `3 | n`, `5 | n`, `7 | n`, `13 | n`, and the parent residue and
60-divisor sieve hypotheses, we prove:

1. **Six new unconditional odd-divisor exclusions** on `a`: `d ∉ {11, 29, 83, 137, 271, 281}`, using
   Lucas primality certificates and short factor chains from `2 ^ (2 d) + 1 | 1 + 2 ^ a | 2 n`
   (raising the least remaining odd prime candidate dividing `a / 6` to `131`).
2. **Six new unconditional 53-adic valuation eliminations**: `v_2(e) ∉ {13, 14, 15, 16, 17, 22}`,
   using Lucas primality certificates on `53 ^ (2 ^ k) + 1 | 1 + 53 ^ e | 2 n`, forcing
   `e % 8192 = 4096 ∨ (262144 | e ∧ e % 8388608 ≠ 4194304)`.
3. **One-shot closure prime forcing (`64 ≤ a`)**: via a single soundness theorem combining the
   unitary-perfect balance equation, `path_bound`, `tail_bound`, and `zleaf_bound` with 17 compact
   kernel-verified closure certificates, every solution with `64 ≤ a` must satisfy
   `127 | n`, `211 | n`, `421 | n`, `3391 | n`, `13567 | n`, and fall into one of three mutually
   exclusive prime-forcing regimes with sharp lower floors on all remaining prime factors:
   * `H1`: `6781 | n`, `¬ 8191 | n`, `53887 | n`, `107773 | n ∨ 131071 | n`, remaining primes `≥ 38745`;
   * `H2`: `¬ 6781 | n`, `8191 | n`, `16381 | n`, `131071 | n ∨ 430783 | n ∨ 524287 | n`, remaining primes `≥ 114877`;
   * `H3`: `¬ 6781 | n`, `8191 | n`, `¬ 16381 | n`, `27127 | n`, `53887 | n`, remaining primes `≥ 69787`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le
  B_step B_anti B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime
  prime_dvd_prime_pow zleaf_form zleaf_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1 (single_dvd
  pair_dvd fac_one odd_dvd five_dvd thirteen_dvd seed_dvd mem_pf)

-- H1: 6781 divides n (hence 8191 does not), forcing 53887, (107773 or 131071), and floor 38745.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    4096 ∣ n.factorization 53 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n → 5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ d ∈ ([5, 7, 9, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109, 113, 127, 139, 149, 163, 179, 181, 191, 193, 197, 199, 223, 227, 229, 233, 241, 251, 257, 263, 269, 277, 293, 307, 311, 313, 331, 337, 347, 349, 359, 373, 379, 383, 389, 397] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    3 ∣ padicValNat 2 n → 7 ∣ n → 13 ∣ n →
    (∀ d ∈ ([11, 29, 83, 137, 271, 281] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    (n.factorization 53 % 8192 = 4096 ∨ (262144 ∣ n.factorization 53 ∧ n.factorization 53 % 8388608 ≠ 4194304)) →
    64 ≤ padicValNat 2 n →
    127 ∣ n → 211 ∣ n → 421 ∣ n → 3391 ∣ n → 13567 ∣ n →
    6781 ∣ n → ¬ 8191 ∣ n → 53887 ∣ n → (107773 ∣ n ∨ 131071 ∣ n) →
    (∀ p ∈ n.primeFactors, p ∉ ([2, 3, 5, 7, 13, 53, 127, 211, 421, 3391, 6781, 13567, 53887] : List ℕ) → 38745 ≤ p) →
    padicValNat 2 n ≤ A

-- H2: 8191 and 16381 divide n (6781 does not), forcing (131071 or 430783 or 524287) and floor 114877.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    4096 ∣ n.factorization 53 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n → 5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ d ∈ ([5, 7, 9, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109, 113, 127, 139, 149, 163, 179, 181, 191, 193, 197, 199, 223, 227, 229, 233, 241, 251, 257, 263, 269, 277, 293, 307, 311, 313, 331, 337, 347, 349, 359, 373, 379, 383, 389, 397] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    3 ∣ padicValNat 2 n → 7 ∣ n → 13 ∣ n →
    (∀ d ∈ ([11, 29, 83, 137, 271, 281] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    (n.factorization 53 % 8192 = 4096 ∨ (262144 ∣ n.factorization 53 ∧ n.factorization 53 % 8388608 ≠ 4194304)) →
    64 ≤ padicValNat 2 n →
    127 ∣ n → 211 ∣ n → 421 ∣ n → 3391 ∣ n → 13567 ∣ n →
    ¬ 6781 ∣ n → 8191 ∣ n → 16381 ∣ n → (131071 ∣ n ∨ 430783 ∣ n ∨ 524287 ∣ n) →
    (∀ p ∈ n.primeFactors, p ∉ ([2, 3, 5, 7, 13, 53, 127, 211, 421, 3391, 8191, 13567, 16381] : List ℕ) → 114877 ≤ p) →
    padicValNat 2 n ≤ A

-- H3: 8191 divides n and neither 6781 nor 16381 divides n, forcing 27127, 53887, and floor 69787.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    4096 ∣ n.factorization 53 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n → 5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ d ∈ ([5, 7, 9, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109, 113, 127, 139, 149, 163, 179, 181, 191, 193, 197, 199, 223, 227, 229, 233, 241, 251, 257, 263, 269, 277, 293, 307, 311, 313, 331, 337, 347, 349, 359, 373, 379, 383, 389, 397] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    3 ∣ padicValNat 2 n → 7 ∣ n → 13 ∣ n →
    (∀ d ∈ ([11, 29, 83, 137, 271, 281] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    (n.factorization 53 % 8192 = 4096 ∨ (262144 ∣ n.factorization 53 ∧ n.factorization 53 % 8388608 ≠ 4194304)) →
    64 ≤ padicValNat 2 n →
    127 ∣ n → 211 ∣ n → 421 ∣ n → 3391 ∣ n → 13567 ∣ n →
    ¬ 6781 ∣ n → 8191 ∣ n → ¬ 16381 ∣ n → 27127 ∣ n → 53887 ∣ n →
    (∀ p ∈ n.primeFactors, p ∉ ([2, 3, 5, 7, 13, 53, 127, 211, 421, 3391, 8191, 13567, 27127, 53887] : List ℕ) → 69787 ≤ p) →
    padicValNat 2 n ≤ A

/- Section 1. Modular exponentiation and Lucas primality (definition-free). -/

theorem powMod_eq (v b : ℕ) : ∀ (f e : ℕ), e < 16 ^ f →
    @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % v) f e = b ^ e % v
  | 0, e, h => by
    have he : e = 0 := by rw [pow_zero] at h; omega
    rw [he, pow_zero]
    rfl
  | f + 1, e, h => by
    have hlt : e / 16 < 16 ^ f := by rw [pow_succ] at h; omega
    change (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % v) f (e / 16)) ^ 16 * b ^ (e % 16) % v = b ^ e % v
    rw [powMod_eq v b f (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem prime_dvd_prod_pow {q : ℕ} (hq : q.Prime) :
    ∀ (es : List (ℕ × ℕ)), (∀ e ∈ es, e.1.Prime) → q ∣ (es.map (fun e => e.1 ^ e.2)).prod →
      ∃ e ∈ es, q = e.1
  | [], _, hd => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.ne_one
  | e :: t, hp, hd => by
    rw [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · exact ⟨e, List.mem_cons_self,
        (Nat.prime_dvd_prime_iff_eq hq (hp e List.mem_cons_self)).mp (hq.dvd_of_dvd_pow h1)⟩
    · obtain ⟨x, hx, rfl⟩ := prime_dvd_prod_pow hq t (fun a ha => hp a (List.mem_cons_of_mem _ ha)) h2
      exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩

theorem prime_of_lucas (p g : ℕ) (es : List (ℕ × ℕ)) (hp2 : 2 ≤ p) (hlt : p < 16 ^ 8)
    (hfac : p - 1 = (es.map (fun e => e.1 ^ e.2)).prod)
    (hpr : ∀ e ∈ es, e.1.Prime)
    (hferm : @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p)
      (fun _ ih n => (ih (n / 16)) ^ 16 * g ^ (n % 16) % p) 8 (p - 1) = 1)
    (hord : es.all (fun e =>
      @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p)
        (fun _ ih n => (ih (n / 16)) ^ 16 * g ^ (n % 16) % p) 8 ((p - 1) / e.1) != 1) = true) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have hcast : ∀ e : ℕ, (g : ZMod p) ^ e = 1 ↔ g ^ e % p = 1 := fun e => by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    change g ^ e % p = 1 % p ↔ g ^ e % p = 1
    rw [h1p]
  refine lucas_primality p (g : ZMod p) ?_ ?_
  · rw [hcast, ← powMod_eq p g 8 (p - 1) (by omega)]
    exact hferm
  · intro q hq hqd
    rw [hfac] at hqd
    obtain ⟨e, he, rfl⟩ := prime_dvd_prod_pow hq es hpr hqd
    have hne := List.all_eq_true.mp hord e he
    rw [bne_iff_ne] at hne
    intro heq
    rw [hcast, ← powMod_eq p g 8 ((p - 1) / e.1) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at heq
    exact hne heq

theorem dvd_pow_add_one_of_powMod (b e q f : ℕ) (he : e < 16 ^ f) (hq : 1 ≤ q)
    (hmod : @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % q)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % q) f e = q - 1) :
    q ∣ b ^ e + 1 := by
  rw [powMod_eq q b f e he] at hmod
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod]
  rcases eq_or_lt_of_le hq with rfl | hgt
  · simp
  · rw [Nat.mod_eq_of_lt hgt, Nat.sub_add_cancel hq, Nat.mod_self]

theorem pow53_dvd {e k : ℕ} (h : e % (2 * 2 ^ k) = 2 ^ k) :
    53 ^ (2 ^ k) + 1 ∣ 1 + 53 ^ e := by
  have he : e = 2 ^ k * (2 * (e / (2 * 2 ^ k)) + 1) := by
    have hdm := Nat.div_add_mod e (2 * 2 ^ k)
    rw [h] at hdm
    calc e = 2 * 2 ^ k * (e / (2 * 2 ^ k)) + 2 ^ k := hdm.symm
      _ = 2 ^ k * (2 * (e / (2 * 2 ^ k)) + 1) := by ring
  have hodd : Odd (2 * (e / (2 * 2 ^ k)) + 1) := ⟨e / (2 * 2 ^ k), rfl⟩
  have key := Odd.nat_add_dvd_pow_add_pow (53 ^ (2 ^ k)) 1 hodd
  rw [one_pow, ← pow_mul, ← he] at key
  rwa [add_comm 1]

/- Section 2. Lucas primality certificates for the 16 witness primes. -/

theorem p_107367629 : Nat.Prime 107367629 :=
  prime_of_lucas 107367629 3 [(2, 2), (29, 1), (113, 1), (8191, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem p_189061 : Nat.Prime 189061 :=
  prime_of_lucas 189061 10 [(2, 2), (3, 1), (5, 1), (23, 1), (137, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem p_94531 : Nat.Prime 94531 :=
  prime_of_lucas 94531 10 [(2, 1), (3, 1), (5, 1), (23, 1), (137, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem p_23633 : Nat.Prime 23633 :=
  prime_of_lucas 23633 5 [(2, 4), (7, 1), (211, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem p_97561 : Nat.Prime 97561 :=
  prime_of_lucas 97561 11 [(2, 3), (3, 2), (5, 1), (271, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem p_48781 : Nat.Prime 48781 :=
  prime_of_lucas 48781 6 [(2, 2), (3, 2), (5, 1), (271, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem p_24391 : Nat.Prime 24391 :=
  prime_of_lucas 24391 3 [(2, 1), (3, 2), (5, 1), (271, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem p_3049 : Nat.Prime 3049 :=
  prime_of_lucas 3049 11 [(2, 3), (3, 1), (127, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem p_3373 : Nat.Prime 3373 :=
  prime_of_lucas 3373 5 [(2, 2), (3, 1), (281, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem p_497221633 : Nat.Prime 497221633 :=
  prime_of_lucas 497221633 5 [(2, 16), (3, 3), (281, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem p_65537 : Nat.Prime 65537 :=
  prime_of_lucas 65537 3 [(2, 16)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem p_2752513 : Nat.Prime 2752513 :=
  prime_of_lucas 2752513 20 [(2, 17), (3, 1), (7, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem p_1376257 : Nat.Prime 1376257 :=
  prime_of_lucas 1376257 5 [(2, 16), (3, 1), (7, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem p_983826433 : Nat.Prime 983826433 :=
  prime_of_lucas 983826433 11 [(2, 18), (3, 3), (139, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem p_786433 : Nat.Prime 786433 :=
  prime_of_lucas 786433 10 [(2, 18), (3, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem p_469762049 : Nat.Prime 469762049 :=
  prime_of_lucas 469762049 3 [(2, 26), (7, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

/- Section 3. Six new unconditional odd-divisor exclusions and six 53-adic valuation eliminations. -/

theorem chain_step {n q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq53 : q ≠ 53) (hqn : q ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ∣ q + 1) : r ∣ n := by
  have hn := h.2.ne'
  have hqpf := mem_pf hn hq hqn
  have h1 : 1 + q ∣ 2 * n := by
    have := single_dvd h hqpf
    rwa [fac_one hn hS hqpf hq2 hq53, pow_one] at this
  exact odd_dvd ((Nat.coprime_primes hr Nat.prime_two).mpr hr2)
    ((show r ∣ 1 + q by rwa [add_comm]).trans h1)

theorem bad_res_contra {n q : ℕ} (hn : n ≠ 0)
    (hres : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4)
    (hq : q.Prime) (hqn : q ∣ n) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hq5 : q ≠ 5) (hq53 : q ≠ 53)
    (hbad : q % 3 ≠ 1 ∨ q % 5 = 4) : False := by
  have := hres q (mem_pf hn hq hqn) hq2 hq3 hq5 hq53
  omega

theorem dup7_contra {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) (h13 : 13 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq53 : q ≠ 53) (hq13 : q ≠ 13) (hqn : q ∣ n)
    (h7q : 7 ∣ q + 1) : False := by
  have hn := h.2.ne'
  have h13pf := mem_pf hn (by norm_num) h13
  have hqpf := mem_pf hn hq hqn
  have hpair := pair_dvd h h13pf hqpf (Ne.symm hq13)
  rw [fac_one hn hS h13pf (by norm_num) (by norm_num), fac_one hn hS hqpf hq2 hq53, pow_one, pow_one] at hpair
  have h49 : 7 ^ 2 ∣ (1 + 13) * (1 + q) := by
    rw [sq, show 1 + q = q + 1 by ring]
    exact mul_dvd_mul (by norm_num : 7 ∣ 1 + 13) h7q
  have h49n : 7 ^ 2 ∣ n := odd_dvd (by norm_num) (h49.trans hpair)
  exact absurd ((hS 7).mp ⟨by norm_num, by norm_num, h49n⟩) (by norm_num)

theorem dup13_contra {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (h4 : padicValNat 2 n % 4 = 2) (h3a : 3 ∣ padicValNat 2 n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq53 : q ≠ 53) (hqn : q ∣ n)
    (h13q : 13 ∣ q + 1) : False := by
  have hn := h.2.ne'
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2pf : 2 ∈ n.primeFactors :=
    mem_pf hn Nat.prime_two ((Nat.prime_two.dvd_iff_one_le_factorization hn).mpr (by omega))
  have hqpf := mem_pf hn hq hqn
  have hpair := pair_dvd h h2pf hqpf (Ne.symm hq2)
  rw [ha, fac_one hn hS hqpf hq2 hq53, pow_one] at hpair
  have h12 : padicValNat 2 n % 12 = 6 := by omega
  have h169 : 13 ^ 2 ∣ (1 + 2 ^ padicValNat 2 n) * (1 + q) := by
    rw [sq, show 1 + q = q + 1 by ring]
    exact mul_dvd_mul (thirteen_dvd h12) h13q
  have h169n : 13 ^ 2 ∣ n := odd_dvd (by norm_num) (h169.trans hpair)
  exact absurd ((hS 13).mp ⟨by norm_num, by norm_num, h169n⟩) (by norm_num)

theorem odd_sieve_extra {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (h4 : padicValNat 2 n % 4 = 2) (h13 : 13 ∣ n)
    (hres : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4) :
    ∀ d ∈ ([11, 29, 83, 137, 271, 281] : List ℕ), ¬ d ∣ padicValNat 2 n := by
  have hn := h.2.ne'
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2pf : 2 ∈ n.primeFactors :=
    mem_pf hn Nat.prime_two ((Nat.prime_two.dvd_iff_one_le_factorization hn).mpr (by omega))
  have hb : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
    have := single_dvd h h2pf
    rwa [ha] at this
  have get_q : ∀ {d q : ℕ}, d % 2 = 1 → d ∣ padicValNat 2 n → q.Prime → q ≠ 2 →
      q ∣ 2 ^ (2 * d) + 1 → q ∣ n := fun {d q} hd hda hq hq2 hqd =>
    odd_dvd ((Nat.coprime_primes hq Nat.prime_two).mpr hq2) ((hqd.trans (seed_dvd h4 hd hda)).trans hb)
  intro d hd hda
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · -- d = 11: 397 | 2^22 + 1, 199 | 397 + 1, 199 % 5 = 4
    have hq1 : 397 ∣ n := get_q (by decide) hda (by norm_num) (by norm_num)
      (dvd_pow_add_one_of_powMod 2 22 397 3 (by norm_num) (by norm_num) (by decide +kernel))
    have hq2 : 199 ∣ n := chain_step h hS (by norm_num) (by norm_num) (by norm_num) hq1
      (by norm_num) (by norm_num) (by decide)
    exact bad_res_contra hn hres (by norm_num) hq2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · -- d = 29: 107367629 | 2^58 + 1, 107367629 % 3 = 2
    have hq1 : 107367629 ∣ n := get_q (by decide) hda p_107367629 (by norm_num)
      (dvd_pow_add_one_of_powMod 2 58 107367629 3 (by norm_num) (by norm_num) (by decide +kernel))
    exact bad_res_contra hn hres p_107367629 hq1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · -- d = 83: 997 | 2^166 + 1, 499 | 997 + 1, 499 % 5 = 4
    have hq1 : 997 ∣ n := get_q (by decide) hda (by norm_num) (by norm_num)
      (dvd_pow_add_one_of_powMod 2 166 997 3 (by norm_num) (by norm_num) (by decide +kernel))
    have hq2 : 499 ∣ n := chain_step h hS (by norm_num) (by norm_num) (by norm_num) hq1
      (by norm_num) (by norm_num) (by decide)
    exact bad_res_contra hn hres (by norm_num) hq2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · -- d = 137: 189061 | 2^274 + 1 -> 94531 -> 23633 (% 3 = 2)
    have hq1 : 189061 ∣ n := get_q (by decide) hda p_189061 (by norm_num)
      (dvd_pow_add_one_of_powMod 2 (2 * 137) 189061 3 (by norm_num) (by norm_num) (by decide +kernel))
    have hq2 : 94531 ∣ n := chain_step h hS p_189061 (by norm_num) (by norm_num) hq1
      p_94531 (by norm_num) (by decide)
    have hq3 : 23633 ∣ n := chain_step h hS p_94531 (by norm_num) (by norm_num) hq2
      p_23633 (by norm_num) (by decide)
    exact bad_res_contra hn hres p_23633 hq3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · -- d = 271: 97561 | 2^542 + 1 -> 48781 -> 24391 -> 3049 (% 5 = 4)
    have hq1 : 97561 ∣ n := get_q (by decide) hda p_97561 (by norm_num)
      (dvd_pow_add_one_of_powMod 2 (2 * 271) 97561 3 (by norm_num) (by norm_num) (by decide +kernel))
    have hq2 : 48781 ∣ n := chain_step h hS p_97561 (by norm_num) (by norm_num) hq1
      p_48781 (by norm_num) (by decide)
    have hq3 : 24391 ∣ n := chain_step h hS p_48781 (by norm_num) (by norm_num) hq2
      p_24391 (by norm_num) (by decide)
    have hq4 : 3049 ∣ n := chain_step h hS p_24391 (by norm_num) (by norm_num) hq3
      p_3049 (by norm_num) (by decide)
    exact bad_res_contra hn hres p_3049 hq4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · -- d = 281: 3373 | 2^562 + 1, 7 | 3373 + 1 contradicts unique supplier 13 of 7
    have hq1 : 3373 ∣ n := get_q (by decide) hda p_3373 (by norm_num)
      (dvd_pow_add_one_of_powMod 2 (2 * 281) 3373 3 (by norm_num) (by norm_num) (by decide +kernel))
    exact dup7_contra h hS h13 p_3373 (by norm_num) (by norm_num) (by norm_num) hq1 (by decide)

theorem v53_restrictions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he4096 : 4096 ∣ n.factorization 53)
    (h4 : padicValNat 2 n % 4 = 2) (h3a : 3 ∣ padicValNat 2 n) (h13 : 13 ∣ n)
    (hres : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4) :
    n.factorization 53 % 8192 = 4096 ∨
      (262144 ∣ n.factorization 53 ∧ n.factorization 53 % 8388608 ≠ 4194304) := by
  have hn := h.2.ne'
  obtain ⟨h53n, -⟩ := simple_of_unique_repeated hn hS
  have h53pf : 53 ∈ n.primeFactors := mem_pf hn (by norm_num) h53n
  have h53b : 1 + 53 ^ n.factorization 53 ∣ 2 * n := single_dvd h h53pf
  have get_q : ∀ {k q : ℕ}, n.factorization 53 % (2 * 2 ^ k) = 2 ^ k → q.Prime → q ≠ 2 →
      q ∣ 53 ^ (2 ^ k) + 1 → q ∣ n := fun {k q} hk hq hq2 hqd =>
    odd_dvd ((Nat.coprime_primes hq Nat.prime_two).mpr hq2) ((hqd.trans (pow53_dvd hk)).trans h53b)
  have hne13 : n.factorization 53 % 16384 ≠ 8192 := fun hk => by
    have hq1 : 497221633 ∣ n := get_q (k := 13) hk p_497221633 (by norm_num)
      (dvd_pow_add_one_of_powMod 53 (2 ^ 13) 497221633 6 (by norm_num) (by norm_num) (by decide +kernel))
    exact dup7_contra h hS h13 p_497221633 (by norm_num) (by norm_num) (by norm_num) hq1 (by decide)
  have hne14 : n.factorization 53 % 32768 ≠ 16384 := fun hk => by
    have hq1 : 65537 ∣ n := get_q (k := 14) hk p_65537 (by norm_num)
      (dvd_pow_add_one_of_powMod 53 (2 ^ 14) 65537 6 (by norm_num) (by norm_num) (by decide +kernel))
    exact bad_res_contra hn hres p_65537 hq1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hne15 : n.factorization 53 % 65536 ≠ 32768 := fun hk => by
    have hq1 : 2752513 ∣ n := get_q (k := 15) hk p_2752513 (by norm_num)
      (dvd_pow_add_one_of_powMod 53 (2 ^ 15) 2752513 6 (by norm_num) (by norm_num) (by decide +kernel))
    have hq2 : 1376257 ∣ n := chain_step h hS p_2752513 (by norm_num) (by norm_num) hq1
      p_1376257 (by norm_num) (by decide)
    exact dup13_contra h hS h4 h3a p_1376257 (by norm_num) (by norm_num) hq2 (by decide)
  have hne16 : n.factorization 53 % 131072 ≠ 65536 := fun hk => by
    have hq1 : 983826433 ∣ n := get_q (k := 16) hk p_983826433 (by norm_num)
      (dvd_pow_add_one_of_powMod 53 (2 ^ 16) 983826433 6 (by norm_num) (by norm_num) (by decide +kernel))
    have hq2 : 173 ∣ n := chain_step h hS p_983826433 (by norm_num) (by norm_num) hq1
      (by norm_num) (by norm_num) (by decide)
    exact bad_res_contra hn hres (by norm_num) hq2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hne17 : n.factorization 53 % 262144 ≠ 131072 := fun hk => by
    have hq1 : 786433 ∣ n := get_q (k := 17) hk p_786433 (by norm_num)
      (dvd_pow_add_one_of_powMod 53 (2 ^ 17) 786433 6 (by norm_num) (by norm_num) (by decide +kernel))
    have hq2 : 11 ∣ n := chain_step h hS p_786433 (by norm_num) (by norm_num) hq1
      (by norm_num) (by norm_num) (by decide)
    exact bad_res_contra hn hres (by norm_num) hq2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hne22 : n.factorization 53 % 8388608 ≠ 4194304 := fun hk => by
    have hq1 : 469762049 ∣ n := get_q (k := 22) hk p_469762049 (by norm_num)
      (dvd_pow_add_one_of_powMod 53 (2 ^ 22) 469762049 6 (by norm_num) (by norm_num) (by decide +kernel))
    exact bad_res_contra hn hres p_469762049 hq1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  clear * - he4096 hne13 hne14 hne15 hne16 hne17 hne22
  obtain ⟨t, ht⟩ := he4096
  by_cases ht2 : t % 2 = 1
  · left; omega
  · right
    refine ⟨⟨t / 64, ?_⟩, hne22⟩
    omega

/- Section 4. Zero-definition one-shot closure engine (overflow + subproducts + tail/zleaf bounds). -/

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ) (S : Finset ℕ),
    (∀ c ∈ S, c ∈ l) → (∀ c ∈ S, 1 ≤ c) → (∏ c ∈ S, c) ≤ N →
    (∏ c ∈ S, c) ∈ l.foldr (fun c acc => acc ++ (acc.map (fun d => c * d)).filter (fun d => decide (d ≤ N))) [1]
  | [], S, hS, _, _ => by
    have hSe : S = ∅ := Finset.eq_empty_of_forall_notMem fun c hc => List.not_mem_nil (hS c hc)
    subst hSe
    simp
  | c :: t, S, hS, h1, hle => by
    classical
    simp only [List.foldr_cons, List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq]
    by_cases hcS : c ∈ S
    · right
      have hmul : ∏ x ∈ S, x = c * ∏ x ∈ S.erase c, x := (Finset.mul_prod_erase S id hcS).symm
      have hc1 : 1 ≤ c := h1 c hcS
      have hle' : (∏ x ∈ S.erase c, x) ≤ N := by
        have : 1 * (∏ x ∈ S.erase c, x) ≤ c * ∏ x ∈ S.erase c, x := Nat.mul_le_mul_right _ hc1
        omega
      refine ⟨⟨∏ x ∈ S.erase c, x, mem_subProdsLe N t (S.erase c) (fun x hx => ?_)
        (fun x hx => h1 x (Finset.mem_of_mem_erase hx)) hle', hmul.symm⟩, hle⟩
      rcases List.mem_cons.mp (hS x (Finset.mem_of_mem_erase hx)) with rfl | hxt
      · exact absurd (Finset.mem_erase.mp hx).1 (not_not.mpr rfl)
      · exact hxt
    · left
      refine mem_subProdsLe N t S (fun x hx => ?_) h1 hle
      rcases List.mem_cons.mp (hS x hx) with rfl | hxt
      · exact absurd hx hcS
      · exact hxt

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (((X.map (fun x : ℕ => x + 1)).prod : ℕ) : ℚ) / (X.prod : ℚ)
  | [], _ => by simp
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem up_kill_list {P : Finset ℕ} {m e : ℕ}
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hXn : X.Nodup)
    (hchk : 2 * X.prod ≤ (X.map (fun x => x + 1)).prod) : False := by
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [List.prod_toFinset _ hXn] at h1
  rw [List.prod_toFinset _ hXn, List.map_id'] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < (X.map (fun x => x + 1)).prod :=
    List.prod_pos fun a ha => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; exact Nat.succ_pos x
  have hK' : 0 < 1 + 53 ^ e := by positivity
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 53 ^ e * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * (1 + 53 ^ e) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (X.map (fun x => x + 1)).prod) :=
    calc 2 ^ (m + 1) * 53 ^ e * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * (53 ^ e * ((∏ p ∈ P \ X.toFinset, p) * (2 * X.prod))) := by ring
      _ ≤ 2 ^ m * ((1 + 53 ^ e) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (X.map (fun x => x + 1)).prod)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.mul_le_mul hQ hchk))
      _ < (2 ^ m + 1) * ((1 + 53 ^ e) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (X.map (fun x => x + 1)).prod)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hK' (Nat.mul_pos hpos hSpos))
      _ = _ := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem floor_of_known {P : Finset ℕ} {m e : ℕ}
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hXn : X.Nodup) {lo : ℕ} (hlo : 2 ≤ lo)
    (hchk : 2 * X.prod * (lo - 1) ≤ (X.map (fun x => x + 1)).prod * lo)
    {p : ℕ} (hp : p ∈ P) (hpX : p ∉ X) : lo ≤ p := by
  by_contra hlt
  obtain ⟨lo', rfl⟩ : ∃ lo', lo = lo' + 1 := ⟨lo - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hchk
  have hplo : p * (lo' + 1) ≤ (p + 1) * lo' := by
    have : p ≤ lo' := by omega
    nlinarith
  have hmul : 2 * (p * X.prod) * lo' ≤ ((p + 1) * (X.map (fun x => x + 1)).prod) * lo' :=
    calc 2 * (p * X.prod) * lo'
        = p * (2 * X.prod * lo') := by ring
      _ ≤ p * ((X.map (fun x => x + 1)).prod * (lo' + 1)) := Nat.mul_le_mul_left p hchk
      _ = (p * (lo' + 1)) * (X.map (fun x => x + 1)).prod := by ring
      _ ≤ ((p + 1) * lo') * (X.map (fun x => x + 1)).prod := Nat.mul_le_mul_right _ hplo
      _ = ((p + 1) * (X.map (fun x => x + 1)).prod) * lo' := by ring
  have hup : 2 * (p :: X).prod ≤ ((p :: X).map (fun x => x + 1)).prod := by
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  refine up_kill_list E (fun x hx => ?_) (List.nodup_cons.mpr ⟨hpX, hXn⟩) hup
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hp
  · exact hXP x hx

theorem zfib53 {N : ℕ} (hN : 5 ≤ N) : ∀ (J i : ℕ) (L : Finset ℕ), 1 ≤ i →
    (∀ q ∈ L, ∃ k j, 1 ≤ k ∧ i ≤ j ∧ q + 1 = 2 ^ k * 53 ^ j) → (∀ q ∈ L, N ≤ q) →
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ J * ((53 : ℚ) ^ (i + J) / ((53 : ℚ) ^ (i + J) - 3))
  | 0, i, L, hi, hL, _ => by
    rw [pow_zero, one_mul, add_zero]
    exact zleaf_bound (by norm_num : 4 ≤ 53) i hi L hL
  | J + 1, i, L, hi, hL, hLN => by
    classical
    have hN5 : (5 : ℚ) ≤ N := by exact_mod_cast hN
    have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
    have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k, q + 1 = 2 ^ k * 53 ^ i)
      (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
    have h1 : ∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k * 53 ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
      refine tail_bound _ _ N rfl (by omega) (fun q hq => hLN q (Finset.mem_filter.mp hq).1)
        (fun q hq q' hq' hlt => ?_)
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hq).2
      obtain ⟨k', hk'⟩ := (Finset.mem_filter.mp hq').2
      have hkk : k < k' := by
        by_contra hge
        have := Nat.mul_le_mul_right (53 ^ i) (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
        omega
      have h3 : 2 ^ (k + 1) * 53 ^ i ≤ 2 ^ k' * 53 ^ i :=
        Nat.mul_le_mul_right (53 ^ i) (Nat.pow_le_pow_right (by norm_num : 0 < 2) hkk)
      have e : 2 ^ (k + 1) * 53 ^ i = 2 * (2 ^ k * 53 ^ i) := by ring
      omega
    have h2 := zfib53 hN J (i + 1) (L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * 53 ^ i)) (by omega)
      (fun q hq => by
        obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
        obtain ⟨k, j, hk, hj, hkj⟩ := hL q hqL
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hlt
        have hji : j = i := by omega
        exact hne ⟨k, hji ▸ hkj⟩)
      (fun q hq => hLN q (Finset.mem_filter.mp hq).1)
    have h0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * 53 ^ i),
        (((q : ℚ) + 1) / ((q : ℚ) - 1)) := Finset.prod_nonneg fun q hq => by
      have : (5 : ℚ) ≤ q := by exact_mod_cast hN.trans (hLN q (Finset.mem_filter.mp hq).1)
      exact div_nonneg (by linarith) (by linarith)
    rw [← hsplit]
    calc (∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k * 53 ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
          ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * 53 ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1))
        ≤ (((N : ℚ) + 1) / ((N : ℚ) - 3)) * ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ J *
            ((53 : ℚ) ^ (i + 1 + J) / ((53 : ℚ) ^ (i + 1 + J) - 3))) := mul_le_mul h1 h2 h0 hT0
      _ = (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) * ((53 : ℚ) ^ (i + (J + 1)) / ((53 : ℚ) ^ (i + (J + 1)) - 3)) := by
          rw [pow_succ, show i + 1 + J = i + (J + 1) by ring]
          ring

theorem final_ineq53 {S Pi N E J : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * (53 ^ 32 + 1) * S * (N + 1) ^ (E + (J + 1)) * 53 ^ (J + 1) <
      2 * 2 ^ 64 * 53 ^ 32 * Pi * (N - 1) ^ E * (N - 3) ^ (J + 1) * (53 ^ (J + 1) - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (((53 : ℚ) ^ 32 + 1) / (53 : ℚ) ^ 32) * ((S : ℚ) / Pi) *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) * ((53 : ℚ) ^ (J + 1) / ((53 : ℚ) ^ (J + 1) - 3))) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have hz3 : 3 < 53 ^ (J + 1) := lt_of_lt_of_le (by norm_num) (Nat.le_self_pow (by omega) 53)
  obtain ⟨w, hw⟩ : ∃ w, 53 ^ (J + 1) = w + 3 := ⟨53 ^ (J + 1) - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  have ew : w + 3 - 3 = w := by omega
  rw [e1, e3, hw, ew] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hwq : (0 : ℚ) < w := by exact_mod_cast (by omega : 0 < w)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have hwz : ((53 : ℚ)) ^ (J + 1) = w + 3 := by exact_mod_cast hw
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (((53 : ℚ) ^ 32 + 1) / (53 : ℚ) ^ 32) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      (((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) ^ (J + 1) *
        ((53 : ℚ) ^ (J + 1) / ((53 : ℚ) ^ (J + 1) - 3))) =
      (((2 : ℚ) ^ 64 + 1) * ((53 : ℚ) ^ 32 + 1) * S * ((k : ℚ) + 3 + 1) ^ (E + (J + 1)) * ((w : ℚ) + 3)) /
        (2 ^ 64 * (53 : ℚ) ^ 32 * Pi * ((k : ℚ) + 2) ^ E * (k : ℚ) ^ (J + 1) * w) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    have e6 : (w : ℚ) + 3 - 3 = w := by ring
    rw [hwz, e4, e5, e6, div_pow, div_pow, pow_add]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem closure_kill {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h53P : 53 ∉ P)
    (hres : ∀ p ∈ P, p ≠ 3 → p ≠ 5 → p % 3 = 1 ∧ p % 5 ≠ 4)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm : 64 ≤ m) (he : 32 ≤ e) (h5m : 5 ∣ 2 ^ m + 1) (h13m : 13 ∣ 2 ^ m + 1)
    (X0 F C O : List ℕ) (N lo J : ℕ)
    (hX0P : ∀ x ∈ X0, x ∈ P) (hFP : ∀ y ∈ F, y ∉ P)
    (hnd : (X0 ++ C).Nodup) (hpos : ∀ x ∈ X0 ++ C, 0 < x)
    (hNlo : 6 ≤ lo ∧ 5 ≤ N ∧ N < 16 ^ 6)
    (hfloor : 2 * X0.prod * (lo - 1) ≤ (X0.map (fun x => x + 1)).prod * lo)
    (hO1 : X0.all (fun x => x == 5 || x == 13 || X0.any (fun y => (y + 1) % x == 0) || O.any (fun z => x == z)) = true)
    (hO2 : C.all (fun c => O.any (fun z => c == z)) = true)
    (hcand : (List.range 5).all (fun j =>
      if 53 ^ j ≤ N then
        (O.foldr (fun c acc => acc ++ (acc.map (fun d => c * d)).filter (fun d => decide (d ≤ N / 53 ^ j))) [1]).all (fun d =>
          (List.range 24).all (fun k =>
            let t := 2 ^ (k + 1) * (53 ^ j * d)
            if lo < t && t ≤ N then
              let v := t - 1
              (v % 3 != 1) || (v % 5 == 4) || (v == 53) ||
              X0.any (fun x => v == x) || F.any (fun x => v == x) || C.any (fun x => v == x) ||
              ([7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ).any (fun q => v % q == 0 && decide (q < v)) ||
              (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v)
                (fun _ ih r => (ih (r / 16)) ^ 16 * 2 ^ (r % 16) % v) 6 (v - 1) != 1 % v)
            else true))
      else true) = true)
    (hnum : (2 ^ 64 + 1) * (53 ^ 32 + 1) * ((X0 ++ C).map (fun x => x + 1)).prod * (N + 1) ^ (O.length + (J + 1)) * 53 ^ (J + 1) <
      2 * 2 ^ 64 * 53 ^ 32 * (X0 ++ C).prod * (N - 1) ^ O.length * (N - 3) ^ (J + 1) * (53 ^ (J + 1) - 3)) :
    False := by
  classical
  have hz : Nat.Prime 53 := by norm_num
  have hnz : ∀ {c : ℕ}, c ≠ 53 → c ∉ ({53} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, S4, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (e := e) hz) E
  have hc5 : ∀ p ∈ P, ¬ 5 ∣ p + 1 := S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5m
  have hc13 : ∀ p ∈ P, ¬ 13 ∣ p + 1 := S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) h13m
  have hX0nd : X0.Nodup := (List.nodup_append.mp hnd).1
  have hopenX0 : ∀ x ∈ X0, x ≠ 5 → x ≠ 13 → (∀ y ∈ X0, ¬ x ∣ y + 1) → x ∈ O := fun x hx h5 h13 hall => by
    have h := List.all_eq_true.mp hO1 x hx
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
    rcases h with ((h | h) | ⟨y, hy, hmod⟩) | ⟨z, hzO, rfl⟩
    · exact absurd h h5
    · exact absurd h h13
    · exact absurd (Nat.dvd_of_mod_eq_zero hmod) (hall y hy)
    · exact hzO
  have hopenC : ∀ c ∈ C, c ∈ O := fun c hc => by
    have h := List.all_eq_true.mp hO2 c hc
    rw [List.any_eq_true] at h
    obtain ⟨z, hzO, hcz⟩ := h
    rw [beq_iff_eq] at hcz
    exact hcz ▸ hzO
  -- Step 1: Every prime of P below N belongs to X0 ++ C.
  have hcl : ∀ p, p ∈ P → p < N → p ∈ X0 ++ C := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp hpN
      by_contra hpXC
      have hpX0 : p ∉ X0 := fun h => hpXC (List.mem_append_left C h)
      have hpC : p ∉ C := fun h => hpXC (List.mem_append_right X0 h)
      have hplo : lo ≤ p := floor_of_known E hX0P hX0nd (by omega) hfloor hp hpX0
      have hpp := (hP p hp).1
      have hp2 := (hP p hp).2
      have hpodd : p % 2 = 1 := by
        rcases hpp.eq_two_or_odd with h2 | h2
        · exact absurd h2 hp2
        · exact h2
      obtain ⟨k, u, hu, hku⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
      have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hku; omega
      obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 53 (by norm_num)
      have hd0 : d ≠ 0 := by rintro rfl; rw [mul_zero] at hjd; exact hu0 hjd
      have hpw : p + 1 = 2 ^ k * (53 ^ j * d) := by rw [hku, hjd]
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        rw [this, pow_zero, one_mul] at hku
        exact hu ⟨(p + 1) / 2, by omega⟩
      have hdvd : d ∣ p + 1 := ⟨2 ^ k * 53 ^ j, by rw [hpw]; ring⟩
      have hd_pf_O : ∀ c ∈ d.primeFactors, c ∈ O := fun c hc => by
        have hcp : c.Prime := Nat.prime_of_mem_primeFactors hc
        have hcd : c ∣ d := Nat.dvd_of_mem_primeFactors hc
        have hc2 : c ≠ 2 := fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _)
        have hc53 : c ≠ 53 := fun h53 => hd (h53 ▸ hcd)
        have hcp1 : c ∣ p + 1 := hcd.trans hdvd
        have hcP : c ∈ P := S1 c hcp hc2 (hnz hc53) p hp hcp1
        have h2c := two_mul_le hcp hc2 hpp hp2 hcp1
        have hcXC : c ∈ X0 ++ C := ih c (by omega) hcP (by omega)
        rcases List.mem_append.mp hcXC with hcX0 | hcC
        · refine hopenX0 c hcX0 (fun e => hc5 p hp (e ▸ hcp1)) (fun e => hc13 p hp (e ▸ hcp1)) fun y hy hcy => ?_
          exact hpX0 ((S3 c hcp hc2 (hnz hc53) p hp y (hX0P y hy) hcp1 hcy) ▸ hy)
        · exact hopenC c hcC
      have hd_prod : ∏ c ∈ d.primeFactors, c = d := by
        have hsq : ∀ c ∈ d.primeFactors, d.factorization c = 1 := fun c hc => by
          have hcp : c.Prime := Nat.prime_of_mem_primeFactors hc
          have hcd : c ∣ d := Nat.dvd_of_mem_primeFactors hc
          have hc2 : c ≠ 2 := fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _)
          have hc53 : c ≠ 53 := fun h53 => hd (h53 ▸ hcd)
          have h1 : 1 ≤ d.factorization c := (hcp.dvd_iff_one_le_factorization hd0).mp hcd
          by_contra hne
          have h2le : 2 ≤ d.factorization c := by omega
          have hcc : c * c ∣ d := by
            rw [← sq]
            exact (hcp.pow_dvd_iff_le_factorization hd0).mpr h2le
          exact S6 c hcp hc2 (hnz hc53) p hp (hcc.trans hdvd)
        calc ∏ c ∈ d.primeFactors, c
            = ∏ c ∈ d.primeFactors, c ^ d.factorization c :=
              Finset.prod_congr rfl fun c hc => by rw [hsq c hc, pow_one]
          _ = d := by
              rw [← Finsupp.prod_of_support_subset _ (subset_of_eq (Nat.support_factorization d).symm) _ (fun _ _ => pow_zero _)]
              exact Nat.prod_factorization_pow_eq_self hd0
      have hwN : 53 ^ j * d ≤ N := by
        have h1 : 2 * (53 ^ j * d) ≤ 2 ^ k * (53 ^ j * d) :=
          Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hk1)
        omega
      have h53jN : 53 ^ j ≤ N := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hd0)).trans hwN
      have hj5 : j < 5 := by
        by_contra hge
        have h1 : 53 ^ 5 ≤ 53 ^ j := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
        have h2 : 16 ^ 6 < 53 ^ 5 := by norm_num
        omega
      have hd_sub : d ∈ O.foldr (fun c acc => acc ++ (acc.map (fun x => c * x)).filter (fun x => decide (x ≤ N / 53 ^ j))) [1] := by
        rw [← hd_prod]
        refine mem_subProdsLe (N / 53 ^ j) O d.primeFactors hd_pf_O
          (fun c hc => (Nat.prime_of_mem_primeFactors hc).one_le) ?_
        rw [hd_prod]
        exact (Nat.le_div_iff_mul_le (by positivity : 0 < 53 ^ j)).mpr (by rw [mul_comm]; exact hwN)
      have hk24 : k - 1 < 24 := by
        by_contra hge
        have hkge : 25 ≤ k := by omega
        have h1 : 2 ^ 25 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hkge
        have h2 : 1 ≤ 53 ^ j * d := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero hd0)
        have h3 : 2 ^ 25 ≤ 2 ^ k * (53 ^ j * d) := h1.trans (Nat.le_mul_of_pos_right _ h2)
        have h4 : 16 ^ 6 < 2 ^ 25 := by norm_num
        omega
      have hchkj := List.all_eq_true.mp hcand j (List.mem_range.mpr hj5)
      rw [if_pos h53jN] at hchkj
      have hchkd := List.all_eq_true.mp hchkj d hd_sub
      have hchkk := List.all_eq_true.mp hchkd (k - 1) (List.mem_range.mpr hk24)
      have ht_eq : 2 ^ (k - 1 + 1) * (53 ^ j * d) = p + 1 := by rw [Nat.sub_add_cancel hk1, hpw]
      have hcond : (decide (lo < 2 ^ (k - 1 + 1) * (53 ^ j * d)) && decide (2 ^ (k - 1 + 1) * (53 ^ j * d) ≤ N)) = true := by
        rw [ht_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        omega
      dsimp only at hchkk
      rw [if_pos (by simpa [ht_eq] using hcond), ht_eq, Nat.add_sub_cancel] at hchkk
      simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchkk
      have hp3 : p ≠ 3 := by omega
      have hp5 : p ≠ 5 := by omega
      have hpres := hres p hp hp3 hp5
      rcases hchkk with (((((((h1 | h2) | h3) | ⟨x, hx, hpx⟩) | ⟨y, hy, hpy⟩) | ⟨c, hc, hpc⟩) | ⟨q, hq, hqdiv, hqlt⟩) | hferm)
      · exact h1 hpres.1
      · exact hpres.2 h2
      · exact h53P (h3 ▸ hp)
      · exact hpX0 (hpx ▸ hx)
      · exact hFP y hy (hpy ▸ hp)
      · exact hpC (hpc ▸ hc)
      · have hq1 : ∀ r ∈ ([7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ), 1 < r := by decide
        have hqgt := hq1 q hq
        rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hqdiv) with h | h <;> omega
      · rw [powMod_eq p 2 6 (p - 1) (by omega)] at hferm
        have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hpp).mpr (Ne.symm hp2)
        have hflt := Nat.ModEq.pow_totient hcop
        rw [Nat.totient_prime hpp] at hflt
        exact hferm hflt
  -- Step 2: Upper-bound the product over P using X = X0 ++ C, path_bound, zfib53, and tail_bound.
  have hN5 : 5 ≤ N := hNlo.2.1
  obtain ⟨g, hg⟩ := exists_child ({53} : Finset ℕ)
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X0 ++ C), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQXC : ∀ q ∈ P.filter (fun p => p ∉ X0 ++ C), q ∉ X0 ++ C := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X0 ++ C), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQXC q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 53 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      have hc53 : g p ≠ 53 := fun e => hcN (Finset.mem_singleton.mpr e)
      exact ⟨hc, hc2, hc53, S1 _ hc hc2 (hnz hc53) p hp (hg p).1,
        two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X0 ++ C), g q ∈ P.filter (fun p => p ∉ X0 ++ C) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X0 ++ C)).card
    (P.filter (fun p => p ∉ X0 ++ C)) rfl
    (fun q hq => (hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact S3 _ hc hc2 (hnz hcz) q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X0 ++ C)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X0 ++ C)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X0 ++ C) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X0 ++ C) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ O := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcXC : g q ∈ X0 ++ C := by
      by_contra hnot
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hnot⟩)
    rcases List.mem_append.mp hcXC with hcX0 | hcC
    · refine hopenX0 (g q) hcX0 (fun e => hc5 q hqP (e ▸ (hg q).1)) (fun e => hc13 q hqP (e ▸ (hg q).1)) fun y hy hcy => ?_
      have hqX0 : q ∉ X0 := fun h => hQXC q (hRQ q hq) (List.mem_append_left C h)
      exact hqX0 ((S3 _ hc hc2 (hnz hcz) q hqP y (hX0P y hy) (hg q).1 hcy) ▸ hy)
    · exact hopenC (g q) hcC
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (hP q (hRP q hq)).1.pos
  have hN5q : (5 : ℚ) ≤ N := by exact_mod_cast hN5
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ O.length := by
    refine (Finset.card_le_card_of_injOn g (t := O.toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he'
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact S3 _ hc hc2 (hnz hcz) q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he' ▸ (hg q').1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 53 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ J * ((53 : ℚ) ^ (1 + J) / ((53 : ℚ) ^ (1 + J) - 3)) := by
    refine zfib53 hN5 J 1 _ le_rfl (fun q hq => ?_)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
    obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqR, hg1'⟩ := Finset.mem_filter.mp hq1
    have hqP := hRP q hqR
    refine zleaf_form hz (by norm_num) (hP q hqP).1 (hP q hqP).2 ((hg q).2.1 (not_not.mp hg1')) ?_
    rintro ⟨k, hk⟩
    rw [hk] at hzq
    exact absurd ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hzq)) (by norm_num)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 53 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 53 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ O.length := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN1 hcardA)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 53 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hz3 : (3 : ℚ) < (53 : ℚ) ^ (1 + J) := by
    have h1 : 3 < 53 ^ (1 + J) := lt_of_lt_of_le (by norm_num) (Nat.le_self_pow (by omega) 53)
    exact_mod_cast h1
  have hZ0 : (0 : ℚ) ≤ (53 : ℚ) ^ (1 + J) / ((53 : ℚ) ^ (1 + J) - 3) := div_nonneg (by linarith) (by linarith)
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ O.length *
        ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) *
          ((53 : ℚ) ^ (J + 1) / ((53 : ℚ) ^ (J + 1) - 3))) := by
    rw [← hsplit1, ← hsplit2]
    have hBC : (∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 53 ∣ q + 1),
          (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
        ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 53 ∣ q + 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) *
          ((53 : ℚ) ^ (J + 1) / ((53 : ℚ) ^ (J + 1) - 3)) := by
      have h := mul_le_mul hprodB hprodC
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (mul_nonneg (pow_nonneg hT0 _) hZ0)
      refine le_trans h (le_of_eq ?_)
      rw [pow_succ, add_comm 1 J]
      ring
    exact mul_le_mul hprodA hBC
      (mul_nonneg
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (pow_nonneg hB0 _)
  -- Step 3: Combine with balance equation and final_ineq53.
  have hbal : (1 + 1 / (2 : ℚ) ^ m) * (((1 + 53 ^ e : ℕ) : ℚ) / (53 ^ e : ℕ)) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hPpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hPpos p hp
    have hKq : (0 : ℚ) < ((53 ^ e : ℕ) : ℚ) := by positivity
    have hcast : ((2 : ℚ) ^ m + 1) * ((1 + 53 ^ e : ℕ) : ℚ) * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * ((53 ^ e : ℕ) : ℚ) * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h ⊢
      exact h
    have hprod_eq : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hPpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [hprod_eq]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hsub : P.filter (fun p => p ∈ X0 ++ C) ⊆ (X0 ++ C).toFinset := fun x hx =>
    List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
  have hprodIn : ∏ p ∈ P.filter (fun p => p ∈ X0 ++ C), (1 + 1 / (p : ℚ)) ≤
      ((((X0 ++ C).map (fun x : ℕ => x + 1)).prod : ℕ) : ℚ) / ((X0 ++ C).prod : ℚ) := by
    rw [← weight_list (X0 ++ C) hpos, ← List.prod_toFinset _ hnd, ← Finset.prod_sdiff hsub]
    have h1 : (1 : ℚ) ≤ ∏ x ∈ (X0 ++ C).toFinset \ P.filter (fun p => p ∈ X0 ++ C), (1 + 1 / (x : ℚ)) := by
      induction ((X0 ++ C).toFinset \ P.filter (fun p => p ∈ X0 ++ C)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha1 : (1 : ℚ) ≤ 1 + 1 / (a : ℚ) := le_add_of_nonneg_right (by positivity)
        nlinarith
    have h2 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∈ X0 ++ C), (1 + 1 / (p : ℚ)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    nlinarith
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X0 ++ C) (fun p => 1 + 1 / (p : ℚ))
  have hPipos : 0 < (X0 ++ C).prod := List.prod_pos hpos
  have hfin := final_ineq53 hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have hKq : (((1 + 53 ^ e : ℕ) : ℚ) / (53 ^ e : ℕ)) ≤ (((53 : ℚ) ^ 32 + 1) / (53 : ℚ) ^ 32) := by
    push_cast
    have hpow : (53 : ℚ) ^ 32 ≤ (53 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hSq : (0 : ℚ) ≤ ((((X0 ++ C).map (fun x : ℕ => x + 1)).prod : ℕ) : ℚ) / ((X0 ++ C).prod : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X0 ++ C), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * (((1 + 53 ^ e : ℕ) : ℚ) / (53 ^ e : ℕ)) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (((53 : ℚ) ^ 32 + 1) / (53 : ℚ) ^ 32) :=
    mul_le_mul (by linarith) hKq (by positivity) (by positivity)
  have h2 : (∏ p ∈ P, (1 + 1 / (p : ℚ))) ≤
      ((((X0 ++ C).map (fun x : ℕ => x + 1)).prod : ℕ) : ℚ) / ((X0 ++ C).prod : ℚ) *
        ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ O.length *
          ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) *
            ((53 : ℚ) ^ (J + 1) / ((53 : ℚ) ^ (J + 1) - 3)))) := by
    rw [← hsplitP]
    exact mul_le_mul hprodIn hQle hQ0 hSq
  have h3 : 2 ≤ (1 + 1 / (2 : ℚ) ^ 64) * (((53 : ℚ) ^ 32 + 1) / (53 : ℚ) ^ 32) *
      (((((X0 ++ C).map (fun x : ℕ => x + 1)).prod : ℕ) : ℚ) / ((X0 ++ C).prod : ℚ)) *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ O.length *
      ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) *
        ((53 : ℚ) ^ (J + 1) / ((53 : ℚ) ^ (J + 1) - 3))) := by
    calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ m) * (((1 + 53 ^ e : ℕ) : ℚ) / (53 ^ e : ℕ)) *
            ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hbal.symm
      _ ≤ (1 + 1 / (2 : ℚ) ^ 64) * (((53 : ℚ) ^ 32 + 1) / (53 : ℚ) ^ 32) *
            (((((X0 ++ C).map (fun x : ℕ => x + 1)).prod : ℕ) : ℚ) / ((X0 ++ C).prod : ℚ) *
              ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ O.length *
                ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) *
                  ((53 : ℚ) ^ (J + 1) / ((53 : ℚ) ^ (J + 1) - 3))))) :=
            mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
      _ = _ := by ring
  linarith

/- Section 5. Main reduction theorem combining all 17 closure certificates. -/

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1.H1 := by
  rintro ⟨A1, hH1⟩ ⟨A2, hH2⟩ ⟨A3, hH3⟩
  refine ⟨max 63 (max A1 (max A2 A3)), fun n h hS he h20 h28 h4 f3 f5 hres hsieve h3a f7 f13 => ?_⟩
  by_cases hm : 64 ≤ padicValNat 2 n
  swap
  · exact le_trans (by omega) (le_max_left 63 _)
  have hsieve2 := odd_sieve_extra h hS h4 f13 hres
  have hv53 := v53_restrictions h hS he h4 h3a f13 hres
  have hn : n ≠ 0 := h.2.ne'
  obtain ⟨h53n, hs⟩ := simple_of_unique_repeated hn hS
  have h53pf : 53 ∈ n.primeFactors := mem_pf hn (by norm_num) h53n
  obtain ⟨hP, E⟩ := kernel_balance_one h h53pf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have h53P : 53 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ)) :=
    fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 53)
  have he32 : 32 ≤ n.factorization 53 := by
    have hpos := (by norm_num : Nat.Prime 53).factorization_pos_of_dvd hn h53n
    have hle := Nat.le_of_dvd hpos he
    omega
  have hresP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ)),
      p ≠ 3 → p ≠ 5 → p % 3 = 1 ∧ p % 5 ≠ 4 := fun p hp hp3 hp5 => by
    have hmem := Finset.mem_filter.mp hp
    have her := Finset.mem_erase.mp hmem.1
    exact hres p her.2 her.1 hp3 hp5 (fun e => hmem.2 (Finset.mem_singleton.mpr e))
  have hP_iff : ∀ {p : ℕ}, p.Prime → p ≠ 2 → p ≠ 53 →
      (p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ)) ↔ p ∣ n) :=
    fun {p} hp hp2 hp53 => by
      simp [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, hp, hn, hp2, hp53]
  have hP_dvd : ∀ {p : ℕ}, p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ)) → p ∣ n :=
    fun hp => Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2
  have h3P : 3 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ)) :=
    (hP_iff (by norm_num) (by norm_num) (by norm_num)).mpr f3
  have h5P : 5 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ)) :=
    (hP_iff (by norm_num) (by norm_num) (by norm_num)).mpr f5
  have h7P : 7 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ)) :=
    (hP_iff (by norm_num) (by norm_num) (by norm_num)).mpr f7
  have h13P : 13 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ)) :=
    (hP_iff (by norm_num) (by norm_num) (by norm_num)).mpr f13
  have h5m : 5 ∣ 2 ^ padicValNat 2 n + 1 := by
    have := five_dvd h4; rwa [add_comm] at this
  have h13m : 13 ∣ 2 ^ padicValNat 2 n + 1 := by
    have h12 : padicValNat 2 n % 12 = 6 := by omega
    have := thirteen_dvd h12; rwa [add_comm] at this
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  -- Certificate 1: 127 ∈ P
  have h127P : 127 ∈ P := by
    by_contra hn127
    exact closure_kill hP h53P hresP E hm he32 h5m h13m
      [3, 5, 7, 13] [127] [211, 421] [211, 421] 2000 65 1
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
      (by intro y hy; rw [List.mem_singleton.mp hy]; exact hn127)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have f127 : 127 ∣ n := hP_dvd h127P
  -- Certificate 2: 211 ∈ P
  have h211P : 211 ∈ P := by
    by_contra hn211
    exact closure_kill hP h53P hresP E hm he32 h5m h13m
      [3, 5, 7, 13, 127] [211] [] [127] 2000 131 1
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by intro y hy; rw [List.mem_singleton.mp hy]; exact hn211)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have f211 : 211 ∣ n := hP_dvd h211P
  -- Certificate 3: 421 ∈ P
  have h421P : 421 ∈ P := by
    by_contra hn421
    exact closure_kill hP h53P hresP E hm he32 h5m h13m
      [3, 5, 7, 13, 127, 211] [421] [3391, 6781] [127, 211, 3391, 6781] 8191 341 2
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by intro y hy; rw [List.mem_singleton.mp hy]; exact hn421)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have f421 : 421 ∣ n := hP_dvd h421P
  -- Certificate 4: 3391 ∈ P
  have h3391P : 3391 ∈ P := by
    by_contra hn3391
    exact closure_kill hP h53P hresP E hm he32 h5m h13m
      [3, 5, 7, 13, 127, 211, 421] [3391] [8191, 13567, 16381, 53887, 107773]
      [127, 421, 8191, 13567, 16381, 53887, 107773] 131071 1784 2
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by intro y hy; rw [List.mem_singleton.mp hy]; exact hn3391)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have f3391 : 3391 ∣ n := hP_dvd h3391P
  -- Certificate 5: 6781 ∈ P ∨ 8191 ∈ P
  have h6781_or_8191 : 6781 ∈ P ∨ 8191 ∈ P := by
    by_contra hboth
    push Not at hboth
    exact closure_kill hP h53P hresP E hm he32 h5m h13m
      [3, 5, 7, 13, 127, 211, 421, 3391] [6781, 8191] [13567, 27127, 53887, 107773, 131071]
      [127, 421, 3391, 13567, 27127, 53887, 107773, 131071] 300000 3766 3
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl; exact hboth.1; exact hboth.2)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  -- Mutual exclusion: ¬ (6781 ∈ P ∧ 8191 ∈ P) by direct overflow
  have hnot_both : ¬ (6781 ∈ P ∧ 8191 ∈ P) := fun ⟨h6781P, h8191P⟩ =>
    up_kill_list E
      (X := [3, 5, 7, 13, 127, 211, 421, 3391, 6781, 8191])
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by decide) (by decide +kernel)
  rcases h6781_or_8191 with h6781P | h8191P
  · -- Branch H1: 6781 ∈ P, 8191 ∉ P
    have hn8191P : 8191 ∉ P := fun h8 => hnot_both ⟨h6781P, h8⟩
    have f6781 : 6781 ∣ n := hP_dvd h6781P
    have nf8191 : ¬ 8191 ∣ n := fun hd => hn8191P ((hP_iff (by norm_num) (by norm_num) (by norm_num)).mpr hd)
    -- Certificate 6: 13567 ∈ P
    have h13567P : 13567 ∈ P := by
      by_contra hn13567
      exact closure_kill hP h53P hresP E hm he32 h5m h13m
        [3, 5, 7, 13, 127, 211, 421, 3391, 6781] [8191, 13567]
        [53887, 107773, 131071, 216991, 430783, 433981, 524287]
        [127, 421, 6781, 53887, 107773, 131071, 216991, 430783, 433981, 524287] 600000 8469 3
        (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> assumption)
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
    have f13567 : 13567 ∣ n := hP_dvd h13567P
    -- Certificate 13: 53887 ∈ P
    have h53887P : 53887 ∈ P := by
      by_contra hn53887
      exact closure_kill hP h53P hresP E hm he32 h5m h13m
        [3, 5, 7, 13, 127, 211, 421, 3391, 6781, 13567] [8191, 53887]
        [131071, 216991, 430783, 433981, 524287, 862207, 1048573, 1438207, 1722373, 1724413]
        [127, 421, 6781, 13567, 131071, 216991, 430783, 433981, 524287, 862207, 1048573, 1438207, 1722373, 1724413] 2500000 22539 3
        (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> assumption)
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
    have f53887 : 53887 ∣ n := hP_dvd h53887P
    -- Certificate 14: 107773 ∈ P ∨ 131071 ∈ P
    have hdisj1 : 107773 ∣ n ∨ 131071 ∣ n := by
      by_contra hno
      push Not at hno
      have hn107 : 107773 ∉ P := fun hm' => hno.1 (hP_dvd hm')
      have hn131 : 131071 ∉ P := fun hm' => hno.2 (hP_dvd hm')
      exact closure_kill hP h53P hresP E hm he32 h5m h13m
        [3, 5, 7, 13, 127, 211, 421, 3391, 6781, 13567, 53887] [8191, 107773, 131071]
        [216991, 430783, 433981, 524287, 1048573, 1438207, 1722373, 3471847]
        [127, 6781, 13567, 53887, 216991, 430783, 433981, 524287, 1048573, 1438207, 1722373, 3471847] 4000000 38745 3
        (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> assumption)
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
    have hfl1 : ∀ p ∈ n.primeFactors,
        p ∉ ([2, 3, 5, 7, 13, 53, 127, 211, 421, 3391, 6781, 13567, 53887] : List ℕ) → 38745 ≤ p := by
      intro p hp hnot
      have hpP : p ∈ P := by
        simp only [P, Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
        refine ⟨⟨fun h2 => hnot (by simp [h2]), hp⟩, fun h53 => hnot (by simp [h53])⟩
      have hpX : p ∉ ([3, 5, 7, 13, 127, 211, 421, 3391, 6781, 13567, 53887] : List ℕ) := by
        intro hx; apply hnot; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
      exact floor_of_known E
        (X := [3, 5, 7, 13, 127, 211, 421, 3391, 6781, 13567, 53887])
        (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by decide) (by norm_num) (by decide +kernel) hpP hpX
    exact (hH1 n h hS he h20 h28 h4 f3 f5 hres hsieve h3a f7 f13 hsieve2 hv53 hm
      f127 f211 f421 f3391 f13567 f6781 nf8191 f53887 hdisj1 hfl1).trans
      ((le_max_left A1 _).trans (le_max_right 63 _))
  · -- Branches H2 & H3: 8191 ∈ P, 6781 ∉ P
    have hn6781P : 6781 ∉ P := fun h6 => hnot_both ⟨h6, h8191P⟩
    have f8191 : 8191 ∣ n := hP_dvd h8191P
    have nf6781 : ¬ 6781 ∣ n := fun hd => hn6781P ((hP_iff (by norm_num) (by norm_num) (by norm_num)).mpr hd)
    -- Certificates 7..12: 13567 ∈ P
    have h13567P : 13567 ∈ P := by
      by_contra hn13567
      by_cases h16 : 16381 ∈ P
      · by_cases h27 : 27127 ∈ P
        · by_cases h53' : 53887 ∈ P
          · by_cases h107 : 107773 ∈ P
            · by_cases h131 : 131071 ∈ P
              · -- Certificate 12: all of 16381, 27127, 53887, 107773, 131071 in P
                exact closure_kill hP h53P hresP E hm he32 h5m h13m
                  [3, 5, 7, 13, 127, 211, 421, 3391, 8191, 16381, 27127, 53887, 107773, 131071] [6781, 13567]
                  [430783, 524287, 1048573, 1438207, 3472771, 4194271, 6945541, 13891081]
                  [127, 16381, 27127, 107773, 131071, 430783, 524287, 1048573, 1438207, 3472771, 4194271, 6945541, 13891081] 16000000 99184 4
                  (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> assumption)
                  (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
                  (by decide +kernel) (by decide +kernel)
              · -- Certificate 11: 131071 ∉ P
                exact closure_kill hP h53P hresP E hm he32 h5m h13m
                  [3, 5, 7, 13, 127, 211, 421, 3391, 8191, 16381, 27127, 53887, 107773] [6781, 13567, 131071]
                  [430783, 524287, 1048573, 1438207]
                  [127, 16381, 27127, 107773, 430783, 524287, 1048573, 1438207] 3000000 56460 3
                  (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> assumption)
                  (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
                  (by decide +kernel) (by decide +kernel)
            · -- Certificate 10: 107773 ∉ P
              exact closure_kill hP h53P hresP E hm he32 h5m h13m
                [3, 5, 7, 13, 127, 211, 421, 3391, 8191, 16381, 27127, 53887] [6781, 13567, 107773]
                [131071, 430783, 524287, 1048573, 1438207, 3472771]
                [127, 16381, 27127, 53887, 131071, 430783, 524287, 1048573, 1438207, 3472771] 4000000 37050 3
                (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
                (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> assumption)
                (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
                (by decide +kernel) (by decide +kernel)
          · -- Certificate 9: 53887 ∉ P
            exact closure_kill hP h53P hresP E hm he32 h5m h13m
              [3, 5, 7, 13, 127, 211, 421, 3391, 8191, 16381, 27127] [6781, 13567, 53887]
              [131071, 430783, 524287, 862207]
              [127, 421, 16381, 27127, 131071, 430783, 524287, 862207] 1000000 21955 3
              (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
              (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> assumption)
              (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
              (by decide +kernel) (by decide +kernel)
        · -- Certificate 8: 27127 ∉ P
          exact closure_kill hP h53P hresP E hm he32 h5m h13m
            [3, 5, 7, 13, 127, 211, 421, 3391, 8191, 16381] [6781, 13567, 27127]
            [53887, 107773, 131071, 430783, 524287, 862207]
            [127, 421, 3391, 16381, 53887, 107773, 131071, 430783, 524287, 862207] 1000000 12134 3
            (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
            (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> assumption)
            (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel)
      · -- Certificate 7: 16381 ∉ P
        exact closure_kill hP h53P hresP E hm he32 h5m h13m
          [3, 5, 7, 13, 127, 211, 421, 3391, 8191] [6781, 16381, 13567]
          [27127, 53887, 107773, 131071, 262111, 430783, 524221, 524287, 862207]
          [127, 421, 3391, 8191, 27127, 53887, 107773, 131071, 262111, 430783, 524221, 524287, 862207] 1000000 6971 3
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> assumption)
          (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel)
    have f13567 : 13567 ∣ n := hP_dvd h13567P
    by_cases h16381P : 16381 ∈ P
    · -- Branch H2: 8191 ∈ P, 16381 ∈ P
      have f16381 : 16381 ∣ n := hP_dvd h16381P
      -- Certificate 15: 131071 ∣ n ∨ 430783 ∣ n ∨ 524287 ∣ n
      have hdisj2 : 131071 ∣ n ∨ 430783 ∣ n ∨ 524287 ∣ n := by
        by_contra hno
        push Not at hno
        have hn131 : 131071 ∉ P := fun hm' => hno.1 (hP_dvd hm')
        have hn430 : 430783 ∉ P := fun hm' => hno.2.1 (hP_dvd hm')
        have hn524 : 524287 ∉ P := fun hm' => hno.2.2 (hP_dvd hm')
        exact closure_kill hP h53P hresP E hm he32 h5m h13m
          [3, 5, 7, 13, 127, 211, 421, 3391, 8191, 13567, 16381] [6781, 131071, 430783, 524287]
          [862207, 1438207, 1724413, 1736191, 2855221, 3448831, 3472771, 6945541]
          [127, 421, 3391, 13567, 16381, 862207, 1438207, 1724413, 1736191, 2855221, 3448831, 3472771, 6945541] 12000000 114877 4
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl | rfl <;> assumption)
          (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel)
      have hfl2 : ∀ p ∈ n.primeFactors,
          p ∉ ([2, 3, 5, 7, 13, 53, 127, 211, 421, 3391, 8191, 13567, 16381] : List ℕ) → 114877 ≤ p := by
        intro p hp hnot
        have hpP : p ∈ P := by
          simp only [P, Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
          refine ⟨⟨fun h2 => hnot (by simp [h2]), hp⟩, fun h53 => hnot (by simp [h53])⟩
        have hpX : p ∉ ([3, 5, 7, 13, 127, 211, 421, 3391, 8191, 13567, 16381] : List ℕ) := by
          intro hx; apply hnot; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
        exact floor_of_known E
          (X := [3, 5, 7, 13, 127, 211, 421, 3391, 8191, 13567, 16381])
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by decide) (by norm_num) (by decide +kernel) hpP hpX
      exact (hH2 n h hS he h20 h28 h4 f3 f5 hres hsieve h3a f7 f13 hsieve2 hv53 hm
        f127 f211 f421 f3391 f13567 nf6781 f8191 f16381 hdisj2 hfl2).trans
        (((le_max_left A2 A3).trans (le_max_right A1 _)).trans (le_max_right 63 _))
    · -- Branch H3: 8191 ∈ P, 16381 ∉ P
      have nf16381 : ¬ 16381 ∣ n := fun hd => h16381P ((hP_iff (by norm_num) (by norm_num) (by norm_num)).mpr hd)
      -- Certificate 16: 27127 ∈ P
      have h27127P : 27127 ∈ P := by
        by_contra hn27127
        exact closure_kill hP h53P hresP E hm he32 h5m h13m
          [3, 5, 7, 13, 127, 211, 421, 3391, 8191, 13567] [6781, 16381, 27127]
          [53887, 107773, 131071, 262111, 430783, 524221, 524287, 862207, 1048447, 1048573, 1438207, 1724413, 1736191, 2096893, 2855221, 3448831]
          [127, 421, 3391, 8191, 13567, 53887, 107773, 131071, 262111, 430783, 524221, 524287, 862207, 1048447, 1048573, 1438207, 1724413, 1736191, 2096893, 2855221, 3448831] 4000000 14337 3
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> assumption)
          (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel)
      have f27127 : 27127 ∣ n := hP_dvd h27127P
      -- Certificate 17: 53887 ∈ P
      have h53887P : 53887 ∈ P := by
        by_contra hn53887
        exact closure_kill hP h53P hresP E hm he32 h5m h13m
          [3, 5, 7, 13, 127, 211, 421, 3391, 8191, 13567, 27127] [6781, 16381, 53887]
          [131071, 262111, 430783, 524221, 524287, 862207, 1048447, 1048573, 1438207, 1724413, 2096893, 3448831, 4194271]
          [127, 421, 8191, 13567, 27127, 131071, 262111, 430783, 524221, 524287, 862207, 1048447, 1048573, 1438207, 1724413, 2096893, 3448831, 4194271] 7000000 30408 3
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> assumption)
          (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel)
      have f53887 : 53887 ∣ n := hP_dvd h53887P
      have hfl3 : ∀ p ∈ n.primeFactors,
          p ∉ ([2, 3, 5, 7, 13, 53, 127, 211, 421, 3391, 8191, 13567, 27127, 53887] : List ℕ) → 69787 ≤ p := by
        intro p hp hnot
        have hpP : p ∈ P := by
          simp only [P, Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
          refine ⟨⟨fun h2 => hnot (by simp [h2]), hp⟩, fun h53 => hnot (by simp [h53])⟩
        have hpX : p ∉ ([3, 5, 7, 13, 127, 211, 421, 3391, 8191, 13567, 27127, 53887] : List ℕ) := by
          intro hx; apply hnot; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
        exact floor_of_known E
          (X := [3, 5, 7, 13, 127, 211, 421, 3391, 8191, 13567, 27127, 53887])
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by decide) (by norm_num) (by decide +kernel) hpP hpX
      exact (hH3 n h hS he h20 h28 h4 f3 f5 hres hsieve h3a f7 f13 hsieve2 hv53 hm
        f127 f211 f421 f3391 f13567 nf6781 f8191 nf16381 f27127 f53887 hfl3).trans
        (((le_max_right A2 A3).trans (le_max_right A1 _)).trans (le_max_right 63 _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R3
