import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R4
import Mathlib

-- Reduction Erdos1052.erdos_1052.R6.H3.R4.H2.R1 of step Erdos1052.erdos_1052.R6.H3.R4.H2

/-!
# Bounded-`v_2` Compactness, Mod-8 Trichotomy, and Mod-48 Witness Sharpening for `Erdos1052.R6.H3.R4.H2`

Reduces `Erdos1052.erdos_1052.R6.H3.R4.H2` (finiteness of Frei's family equipped with
`11 ≤ ω_odd(n)`, `¬ 3 ∣ n`, `¬ Squarefree (n / 2 ^ a)`, mod-6 prime-power rigidity, and a
`2 mod 3` Fermat repeated-prime witness `r`) by proving unconditionally:

1. **Bounded-`v_2` finiteness via Egyptian-fraction compactness**:
   for every `B : ℕ`, `{n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 1 ≤ padicValNat 2 n ∧ padicValNat 2 n ≤ B}.Finite`,
   reducing the `.Finite` goal to uniform upper bounds on `padicValNat 2 n`.
2. **Multiplicative-order cyclotomic congruence theorem and CRT witness sharpening**:
   any odd prime `p ∣ 1 + x ^ (2 ^ r)` forces `p % 2 ^ (r + 1) = 1`. In particular:
   - when `4 ∣ a`, every prime `p ∣ 2 ^ a + 1` satisfies `p % 8 = 1` and `17 ≤ p`;
   - when `8 ∣ a`, `¬ 17 ∣ 2 ^ a + 1`, every prime `p ∣ 2 ^ a + 1` satisfies `p % 16 = 1` and
     `97 ≤ p`, and the `r % 3 = 2` Fermat witness is sharpened by CRT to **`r % 48 = 17` and `113 ≤ r`**;
   - for any even `e`, every odd prime `q ∣ 1 + p ^ e` satisfies `q % 4 = 1`.
3. **Exact 2-adic conservation and odd-part cofactor divisibility**:
   - `∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 = padicValNat 2 n + 1`;
   - for any `p ∈ n.primeFactors.erase 2` with `Even (n.factorization p)`, the odd cofactor
     `(1 + p ^ n.factorization p) / 2` is odd, divides `n / 2 ^ padicValNat 2 n`, is coprime to `p`,
     and possesses a prime factor `q ∈ n.primeFactors.erase 2` with `q % 4 = 1` and `q ≠ p`.

This splits `Erdos1052.erdos_1052.R6.H3.R4.H2` cleanly into three disjoint 2-adic regimes:
- `H1` (`padicValNat 2 n % 4 = 2`): forces `5 ∣ 2 ^ a + 1`, `Even (v_5(n))`, `25 ∣ n / 2 ^ a`,
  odd cofactor `(1 + 5 ^ v_5(n)) / 2 ∣ n / 2 ^ a` with a `1 mod 4` prime factor `q ≠ 5`.
- `H2` (`padicValNat 2 n % 8 = 4`): forces `52 ≤ a`, `¬ 5 ∣ 2 ^ a + 1`, `17 ∣ 2 ^ a + 1`,
  `Even (v_17(n))`, `289 ∣ n / 2 ^ a`, odd cofactor `(1 + 17 ^ v_17(n)) / 2 ∣ n / 2 ^ a` with a
  `1 mod 4` prime factor `q ≠ 17`, and every prime divisor of `2 ^ a + 1` is `≡ 1 (mod 8)` and `≥ 17`.
- `H3` (`8 ∣ padicValNat 2 n`): forces `56 ≤ a`, `¬ 5 ∣ 2 ^ a + 1`, `¬ 17 ∣ 2 ^ a + 1`, every prime
  divisor of `2 ^ a + 1` is `≡ 1 (mod 16)` and `≥ 97`, and sharpens the Fermat repeated-prime
  witness to `r % 48 = 17` and `113 ≤ r` with odd cofactor `(1 + r ^ v_r(n)) / 2 ∣ n / 2 ^ a`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R1

open Finset
open scoped BigOperators

/-- Mod-4 residue `2` regime (`padicValNat 2 n % 4 = 2`): uniform upper bound on `padicValNat 2 n`
carrying `25 ∣ n / 2 ^ a`, `Even (v_5(n))`, odd cofactor `(1 + 5 ^ v_5(n)) / 2 ∣ n / 2 ^ a` with a
`1 mod 4` prime divisor `q ≠ 5`, exact 2-adic conservation, and `11 ≤ ω_odd(n)`. -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    50 ≤ padicValNat 2 n → padicValNat 2 n % 4 = 2 →
    ¬ 3 ∣ n →
    11 ≤ (n.primeFactors.erase 2).card →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    25 ∣ n / 2 ^ padicValNat 2 n →
    Even (n.factorization 5) →
    (1 + 5 ^ n.factorization 5) / 2 ∣ n / 2 ^ padicValNat 2 n →
    Odd ((1 + 5 ^ n.factorization 5) / 2) →
    (∃ q ∈ n.primeFactors.erase 2,
      q ∣ (1 + 5 ^ n.factorization 5) / 2 ∧ q % 4 = 1 ∧ q ≠ 5) →
    (∀ p ∈ n.primeFactors.erase 2,
      7 ≤ p ^ n.factorization p ∧ p ^ n.factorization p % 6 = 1) →
    padicValNat 2 n ≤ A₁

/-- Mod-8 residue `4` regime (`padicValNat 2 n % 8 = 4`, `52 ≤ a`): uniform upper bound on
`padicValNat 2 n` carrying `¬ 5 ∣ 2 ^ a + 1`, `289 ∣ n / 2 ^ a`, `Even (v_17(n))`, odd cofactor
`(1 + 17 ^ v_17(n)) / 2 ∣ n / 2 ^ a` with a `1 mod 4` prime divisor `q ≠ 17`, all prime divisors
of `2 ^ a + 1` satisfying `p ≡ 1 (mod 8)` and `17 ≤ p`, and `11 ≤ ω_odd(n)`. -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    52 ≤ padicValNat 2 n → padicValNat 2 n % 8 = 4 →
    ¬ 3 ∣ n → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    11 ≤ (n.primeFactors.erase 2).card →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    289 ∣ n / 2 ^ padicValNat 2 n →
    Even (n.factorization 17) →
    (1 + 17 ^ n.factorization 17) / 2 ∣ n / 2 ^ padicValNat 2 n →
    Odd ((1 + 17 ^ n.factorization 17) / 2) →
    (∃ q ∈ n.primeFactors.erase 2,
      q ∣ (1 + 17 ^ n.factorization 17) / 2 ∧ q % 4 = 1 ∧ q ≠ 17) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → p % 8 = 1 ∧ 17 ≤ p) →
    (∀ p ∈ n.primeFactors.erase 2,
      7 ≤ p ^ n.factorization p ∧ p ^ n.factorization p % 6 = 1) →
    padicValNat 2 n ≤ A₂

/-- Divisible-by-8 regime (`8 ∣ padicValNat 2 n`, `56 ≤ a`): uniform upper bound on
`padicValNat 2 n` carrying `¬ 5 ∣ 2 ^ a + 1`, `¬ 17 ∣ 2 ^ a + 1`, all prime divisors of
`2 ^ a + 1` satisfying `p ≡ 1 (mod 16)` and `97 ≤ p`, and the CRT-sharpened Fermat repeated-prime
witness `r % 48 = 17` and `113 ≤ r` with odd cofactor `(1 + r ^ v_r(n)) / 2 ∣ n / 2 ^ a`. -/
def H3 : Prop :=
  ∃ A₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    56 ≤ padicValNat 2 n → 8 ∣ padicValNat 2 n →
    ¬ 3 ∣ n → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 →
    11 ≤ (n.primeFactors.erase 2).card →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → p % 16 = 1 ∧ 97 ≤ p) →
    (∀ p ∈ n.primeFactors.erase 2,
      7 ≤ p ^ n.factorization p ∧ p ^ n.factorization p % 6 = 1) →
    (∃ r ∈ n.primeFactors.erase 2,
      r % 48 = 17 ∧ 113 ≤ r ∧ Even (n.factorization r) ∧
      r ∣ 2 ^ padicValNat 2 n + 1 ∧
      r * (2 ^ padicValNat 2 n + 1) ∣ n / 2 ^ padicValNat 2 n ∧
      (1 + r ^ n.factorization r) / 2 ∣ n / 2 ^ padicValNat 2 n ∧
      Odd ((1 + r ^ n.factorization r) / 2)) →
    padicValNat 2 n ≤ A₃

/- ### Section 1: Multiplicative-order congruences and CRT witness bounds -/

lemma prime_mod_two_pow_succ_of_dvd_one_add_pow {p x r : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 1 + x ^ (2 ^ r)) :
    p % (2 ^ (r + 1)) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set z : ZMod p := (x : ZMod p)
  have hzero : ((1 + x ^ (2 ^ r) : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr hd
  have hzpow : z ^ (2 ^ r) = -1 := by
    have h1 : (1 : ZMod p) + z ^ (2 ^ r) = 0 := by
      simpa [z] using hzero
    exact eq_neg_of_add_eq_zero_right h1
  have hzpow2 : z ^ (2 ^ (r + 1)) = 1 := by
    rw [pow_succ, pow_mul, hzpow]
    norm_num
  have hz_ne_zero : z ≠ 0 := by
    intro h0
    have hr0 : 2 ^ r ≠ 0 := by positivity
    rw [h0, zero_pow hr0] at hzpow
    have h10 : (1 : ZMod p) = 0 := by
      simpa using congrArg Neg.neg hzpow.symm
    exact one_ne_zero h10
  have hz_ne_one : z ^ (2 ^ r) ≠ 1 := by
    intro h1
    have h2z : ((2 : ℕ) : ZMod p) = 0 := by
      have : (-1 : ZMod p) = 1 := hzpow.symm.trans h1
      have hadd : (1 : ZMod p) + 1 = 0 := by
        calc
          (1 : ZMod p) + 1 = (-1 : ZMod p) + 1 := by rw [this]
          _ = 0 := neg_add_cancel 1
      simpa [one_add_one_eq_two] using hadd
    have hp_dvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp_dvd2
    have hge := hp.two_le
    omega
  have hdvd_ord : orderOf z ∣ 2 ^ (r + 1) := orderOf_dvd_of_pow_eq_one hzpow2
  obtain ⟨j, hjle, hord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_ord
  have hjeq : j = r + 1 := by
    by_contra hne
    have hjr : j ≤ r := by omega
    have hdiv : orderOf z ∣ 2 ^ r := by
      rw [hord]
      exact Nat.pow_dvd_pow 2 hjr
    exact hz_ne_one (orderOf_dvd_iff_pow_eq_one.mp hdiv)
  have hord_eq : orderOf z = 2 ^ (r + 1) := by rw [hord, hjeq]
  have hflt : z ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hz_ne_zero
  have hdvd_pm1 : 2 ^ (r + 1) ∣ p - 1 := by
    rw [← hord_eq]
    exact orderOf_dvd_of_pow_eq_one hflt
  obtain ⟨m, hm⟩ := hdvd_pm1
  have hp2ge : 2 ≤ p := hp.two_le
  have hpeq : p = 2 ^ (r + 1) * m + 1 := by omega
  have hmod_gt : 1 < 2 ^ (r + 1) := by
    have : 2 ≤ 2 ^ (r + 1) := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [hpeq, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_gt]

lemma prime_mod_four_of_dvd_one_add_even_pow {q e p : ℕ}
    (he : Even e) (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 1 + q ^ e) :
    p % 4 = 1 := by
  obtain ⟨k, rfl⟩ := he
  have hrewrite : 1 + q ^ (k + k) = 1 + (q ^ k) ^ (2 ^ 1) := by
    rw [show k + k = k * 2 by omega, pow_mul, pow_one]
  rw [hrewrite] at hd
  have h := prime_mod_two_pow_succ_of_dvd_one_add_pow (r := 1) hp hp2 hd
  simpa using h

lemma prime_ge_17_of_mod_eight_eq_one {p : ℕ} (hp : p.Prime) (hmod : p % 8 = 1) :
    17 ≤ p := by
  by_contra hlt
  have hcases : p = 1 ∨ p = 9 := by omega
  rcases hcases with rfl | rfl
  · exact hp.ne_one rfl
  · exact absurd hp (by decide)

lemma prime_ge_97_of_mod_sixteen_eq_one_ne_17 {p : ℕ}
    (hp : p.Prime) (hmod : p % 16 = 1) (h17 : p ≠ 17) :
    97 ≤ p := by
  by_contra hlt
  have hcases : p = 1 ∨ p = 33 ∨ p = 49 ∨ p = 65 ∨ p = 81 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact hp.ne_one rfl
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)

lemma prime_mod48_and_ge_113 {r : ℕ}
    (hr : r.Prime) (hm16 : r % 16 = 1) (hm3 : r % 3 = 2) (h17 : r ≠ 17) :
    r % 48 = 17 ∧ 113 ≤ r := by
  have hm48 : r % 48 = 17 := by omega
  have h113 : 113 ≤ r := by
    by_contra hlt
    have hcases : r = 17 ∨ r = 65 := by omega
    rcases hcases with rfl | rfl
    · exact h17 rfl
    · exact absurd hr (by decide)
  exact ⟨hm48, h113⟩

/- ### Section 2: Mod-4 / Mod-8 congruences for `2 ^ a + 1` -/

lemma two_pow_four_mul_mod_five (k : ℕ) : (2 ^ 4) ^ k % 5 = 1 := by
  induction k with
  | zero => simp
  | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num

lemma five_dvd_two_pow_add_one_of_mod4_two {a : ℕ} (ha : a % 4 = 2) :
    5 ∣ 2 ^ a + 1 := by
  have heq : a = 4 * (a / 4) + 2 := by omega
  rw [heq, pow_add, pow_mul]
  have hmod : ((2 ^ 4) ^ (a / 4) * 2 ^ 2) % 5 = 4 := by
    rw [Nat.mul_mod, two_pow_four_mul_mod_five (a / 4)]; norm_num
  omega

lemma not_five_dvd_two_pow_add_one_of_four_dvd {a : ℕ} (ha : 4 ∣ a) :
    ¬ 5 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := ha
  rw [pow_mul]
  have h1 := two_pow_four_mul_mod_five k
  omega

lemma two_pow_eight_mul_mod_seventeen (k : ℕ) : (2 ^ 8) ^ k % 17 = 1 := by
  induction k with
  | zero => simp
  | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num

lemma seventeen_dvd_two_pow_add_one_of_mod8_four {a : ℕ} (ha : a % 8 = 4) :
    17 ∣ 2 ^ a + 1 := by
  have heq : a = 8 * (a / 8) + 4 := by omega
  rw [heq, pow_add, pow_mul]
  have hmod : ((2 ^ 8) ^ (a / 8) * 2 ^ 4) % 17 = 16 := by
    rw [Nat.mul_mod, two_pow_eight_mul_mod_seventeen (a / 8)]; norm_num
  omega

lemma not_seventeen_dvd_two_pow_add_one_of_eight_dvd {a : ℕ} (ha : 8 ∣ a) :
    ¬ 17 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := ha
  rw [pow_mul]
  have h1 := two_pow_eight_mul_mod_seventeen k
  omega

lemma prime_dvd_two_pow_add_one_of_four_dvd {a p : ℕ}
    (ha : 1 ≤ a) (hd4 : 4 ∣ a) (hp : p.Prime) (hd : p ∣ 2 ^ a + 1) :
    p % 8 = 1 ∧ 17 ≤ p := by
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    have hev : Even (2 ^ a) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨t, ht⟩ := hev
    obtain ⟨s, hs⟩ := hd
    omega
  obtain ⟨k, rfl⟩ := hd4
  have hrew : 2 ^ (4 * k) + 1 = 1 + (2 ^ k) ^ (2 ^ 2) := by
    rw [add_comm, mul_comm, pow_mul]
    norm_num
  rw [hrew] at hd
  have hmod : p % 8 = 1 := by
    simpa using prime_mod_two_pow_succ_of_dvd_one_add_pow (r := 2) hp hp2 hd
  exact ⟨hmod, prime_ge_17_of_mod_eight_eq_one hp hmod⟩

lemma prime_dvd_two_pow_add_one_of_eight_dvd {a p : ℕ}
    (ha : 1 ≤ a) (hd8 : 8 ∣ a) (hp : p.Prime) (hd : p ∣ 2 ^ a + 1) :
    p % 16 = 1 ∧ 97 ≤ p := by
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    have hev : Even (2 ^ a) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨t, ht⟩ := hev
    obtain ⟨s, hs⟩ := hd
    omega
  have hp17 : p ≠ 17 := by
    intro h17
    subst h17
    exact not_seventeen_dvd_two_pow_add_one_of_eight_dvd hd8 hd
  obtain ⟨k, rfl⟩ := hd8
  have hrew : 2 ^ (8 * k) + 1 = 1 + (2 ^ k) ^ (2 ^ 3) := by
    rw [add_comm, mul_comm, pow_mul]
    norm_num
  rw [hrew] at hd
  have hmod : p % 16 = 1 := by
    simpa using prime_mod_two_pow_succ_of_dvd_one_add_pow (r := 3) hp hp2 hd
  exact ⟨hmod, prime_ge_97_of_mod_sixteen_eq_one_ne_17 hp hmod hp17⟩

/- ### Section 3: Exact 2-adic conservation and odd-part cofactor divisibility -/

lemma one_add_even_pow_mod_eight {q e : ℕ} (hq : Odd q) (he : Even e) :
    (1 + q ^ e) % 8 = 2 := by
  obtain ⟨m, rfl⟩ := he
  obtain ⟨t, rfl⟩ := hq
  have hsq : (2 * t + 1) ^ 2 % 8 = 1 := by
    have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    rw [this]
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self t
    omega
  have hpow : ∀ k : ℕ, (2 * t + 1) ^ (2 * k) % 8 = 1 := by
    intro k
    rw [pow_mul]
    induction k with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih, hsq]
  have hm := hpow m
  rw [show m + m = 2 * m by omega]
  omega

lemma sum_v2_odd_primes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) :
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 := by
  have hfact_eq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfact_eq]
    omega
  have hprod := OMA.R_Erdos1052_erdos_1052_R6_H3_R4.upc_formula hn
  have hfac := congrArg (fun m => m.factorization 2) hprod
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, hfact_eq,
    ← Finset.add_sum_erase _ (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem] at hfac
  have hnot2 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    intro hd
    have hev : Even (2 ^ n.factorization 2) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨t, ht⟩ := hev
    obtain ⟨s, hs⟩ := hd
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd hnot2, zero_add] at hfac
  omega

lemma half_one_add_even_pow_dvd_odd_part {n p : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors.erase 2)
    (hev : Even (n.factorization p)) :
    Odd ((1 + p ^ n.factorization p) / 2) ∧
      (1 + p ^ n.factorization p) / 2 ∣ n / 2 ^ padicValNat 2 n ∧
      Nat.Coprime ((1 + p ^ n.factorization p) / 2) p := by
  obtain ⟨hp2, hppf⟩ := Finset.mem_erase.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hppf
  have hmod8 : (1 + p ^ n.factorization p) % 8 = 2 :=
    one_add_even_pow_mod_eight (hpp.odd_of_ne_two hp2) hev
  have htwo_mul : 2 * ((1 + p ^ n.factorization p) / 2) = 1 + p ^ n.factorization p := by omega
  have hodd : Odd ((1 + p ^ n.factorization p) / 2) := by
    refine ⟨((1 + p ^ n.factorization p) / 2) / 2, ?_⟩
    omega
  have hdvd_2n : 2 * ((1 + p ^ n.factorization p) / 2) ∣ 2 * n := by
    rw [htwo_mul, ← OMA.R_Erdos1052_erdos_1052_R6_H3_R4.upc_formula hn]
    exact Finset.dvd_prod_of_mem _ hppf
  have hdvd_n : (1 + p ^ n.factorization p) / 2 ∣ n :=
    Nat.dvd_of_mul_dvd_mul_left (by decide) hdvd_2n
  have h2pow_dvd : 2 ^ padicValNat 2 n ∣ n := by
    have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    rw [← hf2]
    exact Nat.ordProj_dvd n 2
  have hn_split : n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) :=
    (Nat.mul_div_cancel' h2pow_dvd).symm
  have hcop2 : Nat.Coprime ((1 + p ^ n.factorization p) / 2) (2 ^ padicValNat 2 n) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    exact hodd
  have hdvd_odd : (1 + p ^ n.factorization p) / 2 ∣ n / 2 ^ padicValNat 2 n := by
    have hdvd_n' : (1 + p ^ n.factorization p) / 2 ∣
        2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) := by
      rwa [← hn_split]
    exact hcop2.dvd_of_dvd_mul_left hdvd_n'
  have hpe : 1 ≤ n.factorization p :=
    (hpp.dvd_iff_one_le_factorization hn.2.ne').mp (Nat.dvd_of_mem_primeFactors hppf)
  have hcop_full : Nat.Coprime (1 + p ^ n.factorization p) p := by
    refine Nat.coprime_of_dvd fun q hq hq1 hqp => ?_
    have hq_pow : q ∣ p ^ n.factorization p := dvd_trans hqp (dvd_pow_self p (by omega))
    exact hq.not_dvd_one ((Nat.dvd_add_left hq_pow).mp hq1)
  have hcop_half : Nat.Coprime ((1 + p ^ n.factorization p) / 2) p :=
    hcop_full.coprime_dvd_left ⟨2, by omega⟩
  exact ⟨hodd, hdvd_odd, hcop_half⟩

lemma exists_prime_factor_half_even_pow {n p : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors.erase 2)
    (hev : Even (n.factorization p)) :
    ∃ q ∈ n.primeFactors.erase 2,
      q ∣ (1 + p ^ n.factorization p) / 2 ∧ q % 4 = 1 ∧ q ≠ p := by
  obtain ⟨hp2, hppf⟩ := Finset.mem_erase.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hppf
  have hp3 : 3 ≤ p := by
    have := hpp.two_le
    omega
  have hpe1 : 1 ≤ n.factorization p :=
    (hpp.dvd_iff_one_le_factorization hn.2.ne').mp (Nat.dvd_of_mem_primeFactors hppf)
  have hpe2 : 2 ≤ n.factorization p := by
    obtain ⟨k, hk⟩ := hev
    omega
  obtain ⟨hodd, hdvd_odd, hcop⟩ := half_one_add_even_pow_dvd_odd_part hn hp hev
  set m := (1 + p ^ n.factorization p) / 2
  have hm_ge : 5 ≤ m := by
    have h1 : 3 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
    have h2 : p ^ 2 ≤ p ^ n.factorization p := Nat.pow_le_pow_right (by omega) hpe2
    have : 9 ≤ p ^ n.factorization p := by omega
    omega
  set q := m.minFac
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqm : q ∣ m := Nat.minFac_dvd m
  have h2pow_dvd : 2 ^ padicValNat 2 n ∣ n := by
    have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    rw [← hf2]
    exact Nat.ordProj_dvd n 2
  have hqn : q ∣ n := dvd_trans (dvd_trans hqm hdvd_odd) (Nat.div_dvd_of_dvd h2pow_dvd)
  have hq2 : q ≠ 2 := by
    intro h2
    rw [h2] at hqm
    obtain ⟨t, ht⟩ := hodd
    obtain ⟨s, hs⟩ := hqm
    omega
  have hqmem : q ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqp, hqn, hn.2.ne'⟩⟩
  have hqp_ne : q ≠ p := by
    intro hEq
    rw [hEq] at hqm
    have hg := Nat.dvd_gcd hqm (dvd_refl p)
    rw [hcop.gcd_eq_one] at hg
    exact hpp.not_dvd_one hg
  have hqfull : q ∣ 1 + p ^ n.factorization p := by
    have hmod8 : (1 + p ^ n.factorization p) % 8 = 2 :=
      one_add_even_pow_mod_eight (hpp.odd_of_ne_two hp2) hev
    exact dvd_trans hqm ⟨2, by omega⟩
  have hq4 : q % 4 = 1 := prime_mod_four_of_dvd_one_add_even_pow hev hqp hq2 hqfull
  exact ⟨q, hqmem, hqm, hq4, hqp_ne⟩

lemma even_exp_of_mod3_two_in_frei {n p : ℕ}
    (hmod6 : ∀ q ∈ n.primeFactors.erase 2,
      7 ≤ q ^ n.factorization q ∧ q ^ n.factorization q % 6 = 1)
    (hp : p ∈ n.primeFactors.erase 2) (hp3 : p % 3 = 2) :
    Even (n.factorization p) := by
  by_contra hnot
  have hodd : Odd (n.factorization p) := Nat.not_even_iff_odd.mp hnot
  have hm2 := OMA.R_Erdos1052_erdos_1052_R6_H3_R4.pow_mod3_of_mod3_eq2_odd hp3 hodd
  have hm6 := (hmod6 p hp).2
  omega

/- ### Section 4: Unconditional bounded-`v_2` finiteness via Egyptian-fraction compactness -/

lemma finite_finsets_prod_one_add_inv (k : ℕ) : ∀ r : ℝ,
    {T : Finset ℕ | T.card = k ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + (q : ℝ)⁻¹) = r}.Finite := by
  induction k with
  | zero =>
    intro r
    refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
    rintro T ⟨hT, -, -⟩
    exact Set.mem_singleton_iff.mpr (Finset.card_eq_zero.mp hT)
  | succ k ih =>
    intro r
    by_cases hr : 1 < r
    · have hlim : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) + (m : ℝ)⁻¹) ^ (k + 1))
          Filter.atTop (nhds 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using this.pow (k + 1)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr))
      refine (Set.Finite.biUnion (Set.finite_lt_nat N) fun m _ =>
        (ih (r / (1 + (m : ℝ)⁻¹))).image (insert m)).subset ?_
      rintro T ⟨hcard, hpos, hprod⟩
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      set m := T.min' hne
      have hmT : m ∈ T := Finset.min'_mem T hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hfac : (0 : ℝ) < 1 + (m : ℝ)⁻¹ := by positivity
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨m, ?_, T.erase m, ⟨?_, ?_, ?_⟩, Finset.insert_erase hmT⟩
      · by_contra hlt
        have hle : r ≤ (1 + (m : ℝ)⁻¹) ^ (k + 1) := by
          rw [← hprod, ← hcard, ← Finset.prod_const]
          refine Finset.prod_le_prod (fun q hq => by positivity) (fun q hq => ?_)
          have : (m : ℝ) ≤ q := by exact_mod_cast Finset.min'_le T q hq
          linarith [inv_anti₀ hm0 this]
        exact absurd (hN m (by omega)) (not_lt.mpr hle)
      · rw [Finset.card_erase_of_mem hmT, hcard]; rfl
      · exact fun q hq => hpos q (Finset.mem_of_mem_erase hq)
      · rw [eq_div_iff hfac.ne', mul_comm, hsplit, hprod]
    · refine Set.Finite.subset Set.finite_empty ?_
      rintro T ⟨hcard, hpos, hprod⟩
      exfalso
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmT⟩ := hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      have h1 : 1 ≤ ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) :=
        Finset.one_le_prod fun q _ => by
          have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
          linarith
      have h2 : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
      have : 1 < (1 + (m : ℝ)⁻¹) * ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) := by nlinarith
      rw [hsplit, hprod] at this
      exact hr this

lemma finite_of_primeFactors_card (k : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}.Finite := by
  have hfin := (finite_finsets_prod_one_add_inv k 2).image (fun T : Finset ℕ => ∏ q ∈ T, q)
  refine hfin.subset ?_
  rintro n ⟨hn, hcard⟩
  have hpos := hn.2
  have hprod := OMA.R_Erdos1052_erdos_1052_R6_H3_R4.upc_formula hn
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    (Nat.prod_primeFactors_pow_factorization hpos.ne').symm
  set f : ℕ → ℕ := fun p => p ^ n.factorization p
  have hinj : Set.InjOn f (n.primeFactors : Set ℕ) := by
    intro p hp q hq hpq
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hpe : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp))
    have hdvd : p ∣ q ^ n.factorization q := by
      change p ∣ f q
      rw [← hpq]
      exact dvd_pow_self p (by omega)
    exact (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hdvd)
  refine ⟨n.primeFactors.image f, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hcard]
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact Nat.pos_of_ne_zero (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  · rw [Finset.prod_image (fun p hp q hq h => hinj hp hq h)]
    have hreal : (∏ p ∈ n.primeFactors, (1 + (f p : ℝ))) =
        2 * (∏ p ∈ n.primeFactors, (f p : ℝ)) := by
      have hcast : ((∏ p ∈ n.primeFactors, (1 + f p) : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) := by
        exact_mod_cast hprod
      rw [Nat.cast_prod, Nat.cast_mul, Nat.cast_ofNat] at hcast
      conv_rhs at hcast => rw [← hself, Nat.cast_prod]
      simpa [f] using hcast
    have hden : (∏ p ∈ n.primeFactors, (f p : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => by
        exact_mod_cast pow_ne_zero (n.factorization p) (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hdiv : (∏ p ∈ n.primeFactors, (1 + (f p : ℝ)⁻¹)) *
        (∏ p ∈ n.primeFactors, (f p : ℝ)) = ∏ p ∈ n.primeFactors, (1 + (f p : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hfp : (f p : ℝ) ≠ 0 := by
        exact_mod_cast pow_ne_zero (n.factorization p) (Nat.prime_of_mem_primeFactors hp).ne_zero
      field_simp [hfp]
      ring
    exact mul_right_cancel₀ hden (hdiv.trans hreal)
  · dsimp only
    rw [Finset.prod_image (fun p hp q hq h => hinj hp hq h)]
    exact hself

lemma finite_of_padicVal_two_le (B : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 1 ≤ padicValNat 2 n ∧ padicValNat 2 n ≤ B}.Finite := by
  have hfin : (⋃ k ∈ Finset.range (B + 3),
      {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => finite_of_primeFactors_card k
  refine hfin.subset ?_
  rintro n ⟨hn, ha1, hle⟩
  have hfact_eq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfact_eq]
    omega
  have hcard_eq : (n.primeFactors.erase 2).card + 1 = n.primeFactors.card :=
    Finset.card_erase_add_one h2mem
  have hodd := (OMA.R_Erdos1052_erdos_1052_R6_H3_R4.upc_two_seed hn ha1).2
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
  exact ⟨n.primeFactors.card, by omega, hn, rfl⟩

/- ### Section 5: Assembly -/

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R6_H3_R4.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine (finite_of_padicVal_two_le (max A1 (max A2 A3))).subset ?_
  rintro n ⟨hn, heven, ha50, hnot3, hcard11, hcard_ub, hnot_sq, hmod6,
    r, hr_er, hr_mod3, hr_ev, hr_dvd_M, hrM_dvd_K⟩
  have ha1 : 1 ≤ padicValNat 2 n := by omega
  have hseed : 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n :=
    (OMA.R_Erdos1052_erdos_1052_R6_H3_R4.upc_two_seed hn ha1).1
  have hsum_v2 := sum_v2_odd_primes hn ha1
  have h2pow_dvd : 2 ^ padicValNat 2 n ∣ n := by
    have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    rw [← hf2]
    exact Nat.ordProj_dvd n 2
  have hn_split : n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) :=
    (Nat.mul_div_cancel' h2pow_dvd).symm
  refine ⟨hn, ha1, ?_⟩
  have htrich : padicValNat 2 n % 4 = 2 ∨ padicValNat 2 n % 8 = 4 ∨ 8 ∣ padicValNat 2 n := by
    obtain ⟨k, hk⟩ := heven
    omega
  rcases htrich with hm2 | hm4 | hd8
  · have h5p : Nat.Prime 5 := by decide
    have h5_K : 5 ∣ n / 2 ^ padicValNat 2 n :=
      dvd_trans (five_dvd_two_pow_add_one_of_mod4_two hm2) hseed
    have h5_n : 5 ∣ n := dvd_trans h5_K (Nat.div_dvd_of_dvd h2pow_dvd)
    have h5_er : 5 ∈ n.primeFactors.erase 2 :=
      Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨h5p, h5_n, hn.2.ne'⟩⟩
    have h5_ev : Even (n.factorization 5) := even_exp_of_mod3_two_in_frei hmod6 h5_er (by decide)
    have h5_ge1 : 1 ≤ n.factorization 5 :=
      (h5p.dvd_iff_one_le_factorization hn.2.ne').mp h5_n
    have h5_ge2 : 2 ≤ n.factorization 5 := by
      obtain ⟨k, hk⟩ := h5_ev
      omega
    have h25_n : 25 ∣ n := by
      have := (h5p.pow_dvd_iff_le_factorization hn.2.ne').mpr h5_ge2
      simpa using this
    have h25_K : 25 ∣ n / 2 ^ padicValNat 2 n := by
      have hcop : Nat.Coprime 25 (2 ^ padicValNat 2 n) := by
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_two_right]
        exact ⟨12, by norm_num⟩
      rw [hn_split] at h25_n
      exact hcop.dvd_of_dvd_mul_left h25_n
    obtain ⟨h5odd, h5half_K, -⟩ := half_one_add_even_pow_dvd_odd_part hn h5_er h5_ev
    have hq5 := exists_prime_factor_half_even_pow hn h5_er h5_ev
    exact (hA1 n hn ha50 hm2 hnot3 hcard11 hsum_v2 hnot_sq h25_K h5_ev
      h5half_K h5odd hq5 hmod6).trans (le_max_left A1 (max A2 A3))
  · have ha52 : 52 ≤ padicValNat 2 n := by omega
    have hd4 : 4 ∣ padicValNat 2 n := by omega
    have hnot5 : ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 :=
      not_five_dvd_two_pow_add_one_of_four_dvd hd4
    have h17p : Nat.Prime 17 := by decide
    have h17_K : 17 ∣ n / 2 ^ padicValNat 2 n :=
      dvd_trans (seventeen_dvd_two_pow_add_one_of_mod8_four hm4) hseed
    have h17_n : 17 ∣ n := dvd_trans h17_K (Nat.div_dvd_of_dvd h2pow_dvd)
    have h17_er : 17 ∈ n.primeFactors.erase 2 :=
      Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨h17p, h17_n, hn.2.ne'⟩⟩
    have h17_ev : Even (n.factorization 17) :=
      even_exp_of_mod3_two_in_frei hmod6 h17_er (by decide)
    have h17_ge1 : 1 ≤ n.factorization 17 :=
      (h17p.dvd_iff_one_le_factorization hn.2.ne').mp h17_n
    have h17_ge2 : 2 ≤ n.factorization 17 := by
      obtain ⟨k, hk⟩ := h17_ev
      omega
    have h289_n : 289 ∣ n := by
      have := (h17p.pow_dvd_iff_le_factorization hn.2.ne').mpr h17_ge2
      simpa using this
    have h289_K : 289 ∣ n / 2 ^ padicValNat 2 n := by
      have hcop : Nat.Coprime 289 (2 ^ padicValNat 2 n) := by
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_two_right]
        exact ⟨144, by norm_num⟩
      rw [hn_split] at h289_n
      exact hcop.dvd_of_dvd_mul_left h289_n
    obtain ⟨h17odd, h17half_K, -⟩ := half_one_add_even_pow_dvd_odd_part hn h17_er h17_ev
    have hq17 := exists_prime_factor_half_even_pow hn h17_er h17_ev
    have hp8 : ∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → p % 8 = 1 ∧ 17 ≤ p :=
      fun p hp hd => prime_dvd_two_pow_add_one_of_four_dvd ha1 hd4 hp hd
    exact (hA2 n hn ha52 hm4 hnot3 hnot5 hcard11 hsum_v2 hnot_sq h289_K h17_ev
      h17half_K h17odd hq17 hp8 hmod6).trans
      ((le_max_left A2 A3).trans (le_max_right A1 (max A2 A3)))
  · have ha56 : 56 ≤ padicValNat 2 n := by
      obtain ⟨k, hk⟩ := hd8
      omega
    have hd4 : 4 ∣ padicValNat 2 n := dvd_trans (by decide : 4 ∣ 8) hd8
    have hnot5 : ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 :=
      not_five_dvd_two_pow_add_one_of_four_dvd hd4
    have hnot17 : ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 :=
      not_seventeen_dvd_two_pow_add_one_of_eight_dvd hd8
    have hp16 : ∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → p % 16 = 1 ∧ 97 ≤ p :=
      fun p hp hd => prime_dvd_two_pow_add_one_of_eight_dvd ha1 hd8 hp hd
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr_er).2
    obtain ⟨hr_mod16, _⟩ := hp16 r hrp hr_dvd_M
    have hr_ne17 : r ≠ 17 := by
      intro h17
      subst h17
      exact hnot17 hr_dvd_M
    obtain ⟨hr_mod48, hr_ge113⟩ := prime_mod48_and_ge_113 hrp hr_mod16 hr_mod3 hr_ne17
    obtain ⟨hrodd, hrhalf_K, -⟩ := half_one_add_even_pow_dvd_odd_part hn hr_er hr_ev
    have hwit : ∃ r ∈ n.primeFactors.erase 2,
        r % 48 = 17 ∧ 113 ≤ r ∧ Even (n.factorization r) ∧
        r ∣ 2 ^ padicValNat 2 n + 1 ∧
        r * (2 ^ padicValNat 2 n + 1) ∣ n / 2 ^ padicValNat 2 n ∧
        (1 + r ^ n.factorization r) / 2 ∣ n / 2 ^ padicValNat 2 n ∧
        Odd ((1 + r ^ n.factorization r) / 2) :=
      ⟨r, hr_er, hr_mod48, hr_ge113, hr_ev, hr_dvd_M, hrM_dvd_K, hrhalf_K, hrodd⟩
    exact (hA3 n hn ha56 hd8 hnot3 hnot5 hnot17 hcard11 hsum_v2 hnot_sq hp16 hmod6 hwit).trans
      ((le_max_right A2 A3).trans (le_max_right A1 (max A2 A3)))

end OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R1
