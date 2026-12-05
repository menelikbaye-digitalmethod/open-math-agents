import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3
import Mathlib

-- Reduction Erdos1052.erdos_1052.R6.H3.R3.H2.R1 of step Erdos1052.erdos_1052.R6.H3.R3.H2

/-!
# Mod-8 2-Adic Dichotomy, 17-Adic Branching, and Cyclotomic-Order Prime Constraints

Reduces `Erdos1052.erdos_1052.R6.H3.R3.H2` (uniform bound on `v_2(n)` in Frei's family when
`4 ∣ v_2(n)` and `52 ≤ v_2(n)`) by proving unconditionally:

1. **Multiplicative-order congruence for prime divisors of `1 + x ^ (2 ^ r)`**:
   any odd prime `p ∣ 1 + x ^ (2 ^ r)` gives `x` exact multiplicative order `2 ^ (r + 1)` in
   `(ZMod p)ˣ`, forcing `p % 2 ^ (r + 1) = 1`. Consequently:
   - for `4 ∣ a`, every prime `p ∣ 1 + 2 ^ a` satisfies `p % 8 = 1` and `17 ≤ p`;
   - for `8 ∣ a`, `¬ 17 ∣ 1 + 2 ^ a`, and every prime `p ∣ 1 + 2 ^ a` satisfies `p % 16 = 1`
     and `97 ≤ p`;
   - for any even `e`, every odd prime `q ∣ 1 + p ^ e` satisfies `q % 4 = 1`.
2. **Exact 2-adic conservation and odd-cofactor divisibility**:
   - `∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 = n.factorization 2 + 1`;
   - for every odd prime `p ∈ n.primeFactors` with `Even (n.factorization p)`, the odd cofactor
     `(1 + p ^ n.factorization p) / 2` is odd, coprime to `p`, divides `n`, and
     `(1 + p ^ n.factorization p).factorization 2 = 1`.
3. **Mod-8 / 17-adic dichotomy on `a = n.factorization 2`** (given `4 ∣ a` and `52 ≤ a`):
   - `H1` (`a % 8 = 4`): forces `17 ∣ 1 + 2 ^ a ∣ n`, hence `Even (v_17(n))`, `289 ∣ n`,
     `(1 + 17 ^ v_17(n)) / 2 ∣ n` (odd), and a prime `q ∈ n.primeFactors` with `q ≠ 17`,
     `q % 4 = 1`, `q ∣ (1 + 17 ^ v_17(n)) / 2`.
   - `H2` (`8 ∣ a`): forces `56 ≤ a`, `¬ 17 ∣ 1 + 2 ^ a`, every prime `p ∣ 1 + 2 ^ a` has
     `p % 16 = 1` and `97 ≤ p`, and at least one such prime lies in `n.primeFactors`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R1

open Finset
open scoped BigOperators

/-- Frei's family with `v_2(n) % 8 = 4`: forces `17 ∣ 1 + 2 ^ a ∣ n`, `Even (v_17(n))`,
`289 ∣ n`, odd cofactor `(1 + 17 ^ v_17(n)) / 2 ∣ n` with a prime divisor `q ≡ 1 (mod 4)`,
`q ≠ 17`, every prime divisor of `1 + 2 ^ a` satisfying `p ≡ 1 (mod 8)` and `17 ≤ p`, and
exact 2-adic conservation. -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    52 ≤ n.factorization 2 → n.factorization 2 % 8 = 4 →
    ¬ 3 ∣ n → ¬ 5 ∣ 1 + 2 ^ n.factorization 2 →
    1 + 2 ^ n.factorization 2 ∣ n →
    289 ∣ n → Even (n.factorization 17) →
    (1 + 17 ^ n.factorization 17) / 2 ∣ n →
    Odd ((1 + 17 ^ n.factorization 17) / 2) →
    (∃ q ∈ n.primeFactors, q ∣ (1 + 17 ^ n.factorization 17) / 2 ∧ q % 4 = 1 ∧ q ≠ 17) →
    (∀ p : ℕ, p.Prime → p ∣ 1 + 2 ^ n.factorization 2 → p % 8 = 1 ∧ 17 ≤ p) →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 6 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p % 3 = 2 →
      Even (n.factorization p) ∧ (1 + p ^ n.factorization p) % 8 = 2) →
    n.factorization 2 ≤ A₁

/-- Frei's family with `8 ∣ v_2(n)` (`56 ≤ v_2(n)`): `¬ 17 ∣ 1 + 2 ^ a`, `1 + 2 ^ a ∣ n`,
every prime divisor of `1 + 2 ^ a` satisfies `p ≡ 1 (mod 16)` and `97 ≤ p` (with at least one
such prime in `n.primeFactors`), and exact 2-adic conservation. -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    56 ≤ n.factorization 2 → 8 ∣ n.factorization 2 →
    ¬ 3 ∣ n → ¬ 5 ∣ 1 + 2 ^ n.factorization 2 →
    ¬ 17 ∣ 1 + 2 ^ n.factorization 2 →
    1 + 2 ^ n.factorization 2 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ 1 + 2 ^ n.factorization 2 → p % 16 = 1 ∧ 97 ≤ p) →
    (∃ p ∈ n.primeFactors, p ∣ 1 + 2 ^ n.factorization 2 ∧ p % 16 = 1 ∧ 97 ≤ p) →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 6 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p % 3 = 2 →
      Even (n.factorization p) ∧ (1 + p ^ n.factorization p) % 8 = 2) →
    n.factorization 2 ≤ A₂

/- ### Section 1: Multiplicative-order congruences for prime divisors of `1 + x ^ (2 ^ r)` -/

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

lemma prime_mod_four_of_dvd_one_add_even_pow {q e p : ℕ}
    (he : Even e) (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 1 + q ^ e) :
    p % 4 = 1 := by
  obtain ⟨k, rfl⟩ := he
  have hrewrite : 1 + q ^ (k + k) = 1 + (q ^ k) ^ (2 ^ 1) := by
    rw [show k + k = k * 2 by omega, pow_mul, pow_one]
  rw [hrewrite] at hd
  have h := prime_mod_two_pow_succ_of_dvd_one_add_pow (r := 1) hp hp2 hd
  simpa using h

/- ### Section 2: Mod-8 / 17-adic and Mod-15 / 7-adic congruences on `1 + 2 ^ a` -/

lemma two_pow_eight_mul_mod_seventeen (k : ℕ) : (2 ^ 8) ^ k % 17 = 1 := by
  induction k with
  | zero => simp
  | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num

lemma seventeen_dvd_one_add_two_pow_of_mod8_four {a : ℕ} (ha : a % 8 = 4) :
    17 ∣ 1 + 2 ^ a := by
  have heq : a = 8 * (a / 8) + 4 := by omega
  rw [heq, pow_add, pow_mul]
  have hmod : ((2 ^ 8) ^ (a / 8) * 2 ^ 4) % 17 = 16 := by
    rw [Nat.mul_mod, two_pow_eight_mul_mod_seventeen (a / 8)]; norm_num
  omega

lemma not_seventeen_dvd_one_add_two_pow_of_eight_dvd {a : ℕ} (ha : 8 ∣ a) :
    ¬ 17 ∣ 1 + 2 ^ a := by
  obtain ⟨k, rfl⟩ := ha
  rw [pow_mul]
  have h1 := two_pow_eight_mul_mod_seventeen k
  omega

lemma one_add_two_pow_mod_fifteen_of_four_dvd {a : ℕ} (ha : 4 ∣ a) :
    (1 + 2 ^ a) % 15 = 2 := by
  obtain ⟨k, rfl⟩ := ha
  rw [pow_mul]
  have h16 : ∀ m : ℕ, (2 ^ 4) ^ m % 15 = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
  have h1 := h16 k
  omega

lemma not_seven_dvd_one_add_two_pow (a : ℕ) : ¬ 7 ∣ 1 + 2 ^ a := by
  have h8 : ∀ m : ℕ, (2 ^ 3) ^ m % 7 = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
  have heq : a = 3 * (a / 3) + a % 3 := by omega
  have hrem : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rw [heq, pow_add, pow_mul]
  rcases hrem with hr | hr | hr
  · rw [hr]
    have hm : ((2 ^ 3) ^ (a / 3) * 2 ^ 0) % 7 = 1 := by
      rw [Nat.mul_mod, h8 (a / 3)]; norm_num
    omega
  · rw [hr]
    have hm : ((2 ^ 3) ^ (a / 3) * 2 ^ 1) % 7 = 2 := by
      rw [Nat.mul_mod, h8 (a / 3)]; norm_num
    omega
  · rw [hr]
    have hm : ((2 ^ 3) ^ (a / 3) * 2 ^ 2) % 7 = 4 := by
      rw [Nat.mul_mod, h8 (a / 3)]; norm_num
    omega

lemma prime_dvd_one_add_two_pow_of_four_dvd {a p : ℕ}
    (ha : 1 ≤ a) (hd4 : 4 ∣ a) (hp : p.Prime) (hd : p ∣ 1 + 2 ^ a) :
    p % 8 = 1 ∧ 17 ≤ p := by
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    have hev : Even (2 ^ a) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨t, ht⟩ := hev
    obtain ⟨s, hs⟩ := hd
    omega
  obtain ⟨k, rfl⟩ := hd4
  have hrew : 1 + 2 ^ (4 * k) = 1 + (2 ^ k) ^ (2 ^ 2) := by
    rw [mul_comm, pow_mul]
    norm_num
  rw [hrew] at hd
  have hmod : p % 8 = 1 := by
    simpa using prime_mod_two_pow_succ_of_dvd_one_add_pow (r := 2) hp hp2 hd
  exact ⟨hmod, prime_ge_17_of_mod_eight_eq_one hp hmod⟩

lemma prime_dvd_one_add_two_pow_of_eight_dvd {a p : ℕ}
    (ha : 1 ≤ a) (hd8 : 8 ∣ a) (hp : p.Prime) (hd : p ∣ 1 + 2 ^ a) :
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
    exact not_seventeen_dvd_one_add_two_pow_of_eight_dvd hd8 hd
  obtain ⟨k, rfl⟩ := hd8
  have hrew : 1 + 2 ^ (8 * k) = 1 + (2 ^ k) ^ (2 ^ 3) := by
    rw [mul_comm, pow_mul]
    norm_num
  rw [hrew] at hd
  have hmod : p % 16 = 1 := by
    simpa using prime_mod_two_pow_succ_of_dvd_one_add_pow (r := 3) hp hp2 hd
  exact ⟨hmod, prime_ge_97_of_mod_sixteen_eq_one_ne_17 hp hmod hp17⟩

/- ### Section 3: Exact 2-adic conservation and odd-cofactor divisibility -/

lemma sum_v2_odd_primes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
  have h2dvd : 2 ∣ n := OMA.R_Erdos1052_erdos_1052_R6_H3_R3.two_dvd_of_isUnitaryPerfect hn
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn.2.ne'⟩
  have ha1 : 1 ≤ n.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mp h2dvd
  have hprod := OMA.R_Erdos1052_erdos_1052_R6_H3_R3.prod_unitary_eq_two_mul hn
  have hfac := congrArg (fun m => m.factorization 2) hprod
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self,
    ← Finset.add_sum_erase _ (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem] at hfac
  have hnot2 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    intro hd
    have hev : Even (2 ^ n.factorization 2) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨t, ht⟩ := hev
    obtain ⟨s, hs⟩ := hd
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd hnot2, zero_add] at hfac
  omega

lemma one_add_prime_pow_dvd_two_mul {n p : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors) :
    1 + p ^ n.factorization p ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R6_H3_R3.prod_unitary_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem _ hp

lemma half_one_add_even_pow_props {n p : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors)
    (hp2 : p ≠ 2) (hev : Even (n.factorization p)) :
    Odd ((1 + p ^ n.factorization p) / 2) ∧
      (1 + p ^ n.factorization p) / 2 ∣ n ∧
      (1 + p ^ n.factorization p).factorization 2 = 1 ∧
      Nat.Coprime ((1 + p ^ n.factorization p) / 2) p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hmod8 : (1 + p ^ n.factorization p) % 8 = 2 :=
    OMA.R_Erdos1052_erdos_1052_R6_H3_R3.one_add_even_pow_mod_eight (hpp.odd_of_ne_two hp2) hev
  have htwo_mul : 2 * ((1 + p ^ n.factorization p) / 2) = 1 + p ^ n.factorization p := by omega
  have hodd : Odd ((1 + p ^ n.factorization p) / 2) := by
    refine ⟨((1 + p ^ n.factorization p) / 2) / 2, ?_⟩
    omega
  have hdvd_two : 2 * ((1 + p ^ n.factorization p) / 2) ∣ 2 * n := by
    rw [htwo_mul]
    exact one_add_prime_pow_dvd_two_mul hn hp
  have hdvd_n : (1 + p ^ n.factorization p) / 2 ∣ n :=
    Nat.dvd_of_mul_dvd_mul_left (by decide) hdvd_two
  have hm_ne : (1 + p ^ n.factorization p) / 2 ≠ 0 := by omega
  have hnot2m : ¬ 2 ∣ (1 + p ^ n.factorization p) / 2 := by
    obtain ⟨t, ht⟩ := hodd
    omega
  have hv2 : (1 + p ^ n.factorization p).factorization 2 = 1 := by
    rw [← htwo_mul, Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hm_ne,
      Finsupp.add_apply, Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd hnot2m, add_zero]
  have hpe : 1 ≤ n.factorization p :=
    (hpp.dvd_iff_one_le_factorization hn.2.ne').mp (Nat.dvd_of_mem_primeFactors hp)
  have hcop_full : Nat.Coprime (1 + p ^ n.factorization p) p := by
    refine Nat.coprime_of_dvd fun q hq hq1 hqp => ?_
    have hq_pow : q ∣ p ^ n.factorization p := dvd_trans hqp (dvd_pow_self p (by omega))
    have hq_one : q ∣ 1 := (Nat.dvd_add_left hq_pow).mp hq1
    exact hq.not_dvd_one hq_one
  have hcop_half : Nat.Coprime ((1 + p ^ n.factorization p) / 2) p :=
    hcop_full.coprime_dvd_left ⟨2, by omega⟩
  exact ⟨hodd, hdvd_n, hv2, hcop_half⟩

lemma exists_prime_factor_half_seventeen {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h289 : 289 ∣ n)
    (h17ev : Even (n.factorization 17)) :
    ∃ q ∈ n.primeFactors, q ∣ (1 + 17 ^ n.factorization 17) / 2 ∧ q % 4 = 1 ∧ q ≠ 17 := by
  have h17p : Nat.Prime 17 := by decide
  have h17dvd : 17 ∣ n := dvd_trans (by decide : 17 ∣ 289) h289
  have h17m : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h17p, h17dvd, hn.2.ne'⟩
  have h17e : 2 ≤ n.factorization 17 := by
    have hpow : 17 ^ 2 ∣ n := by simpa using h289
    exact (h17p.pow_dvd_iff_le_factorization hn.2.ne').mp hpow
  obtain ⟨hodd, hdvd_n, -, hcop⟩ := half_one_add_even_pow_props hn h17m (by decide) h17ev
  set m := (1 + 17 ^ n.factorization 17) / 2
  have hm_ge : 145 ≤ m := by
    have hpow_ge : 17 ^ 2 ≤ 17 ^ n.factorization 17 := Nat.pow_le_pow_right (by decide) h17e
    have : 289 ≤ 17 ^ n.factorization 17 := by simpa using hpow_ge
    omega
  set q := m.minFac
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hqn : q ∣ n := dvd_trans hqm hdvd_n
  have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqn, hn.2.ne'⟩
  have hq2 : q ≠ 2 := by
    intro h2
    rw [h2] at hqm
    obtain ⟨t, ht⟩ := hodd
    obtain ⟨s, hs⟩ := hqm
    omega
  have hq17 : q ≠ 17 := by
    intro h17
    rw [h17] at hqm
    have hg := Nat.dvd_gcd hqm (dvd_refl 17)
    rw [hcop.gcd_eq_one] at hg
    exact h17p.not_dvd_one hg
  have hqfull : q ∣ 1 + 17 ^ n.factorization 17 := by
    have hmod8 : (1 + 17 ^ n.factorization 17) % 8 = 2 :=
      OMA.R_Erdos1052_erdos_1052_R6_H3_R3.one_add_even_pow_mod_eight (by decide) h17ev
    exact dvd_trans hqm ⟨2, by omega⟩
  have hq4 : q % 4 = 1 := prime_mod_four_of_dvd_one_add_even_pow h17ev hqp hq2 hqfull
  exact ⟨q, hqmem, hqm, hq4, hq17⟩

lemma exists_prime_factor_one_add_two_pow_eight {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 56 ≤ n.factorization 2) (hd8 : 8 ∣ n.factorization 2) :
    ∃ p ∈ n.primeFactors, p ∣ 1 + 2 ^ n.factorization 2 ∧ p % 16 = 1 ∧ 97 ≤ p := by
  have hdvd_n := OMA.R_Erdos1052_erdos_1052_R6_H3_R3.one_add_two_pow_dvd hn
  set M := 1 + 2 ^ n.factorization 2
  have hM_gt : 1 < M := by
    have hpow : 1 ≤ 2 ^ n.factorization 2 := Nat.one_le_pow _ _ (by decide)
    have hpow2 : 2 ≤ 2 ^ n.factorization 2 := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  set p := M.minFac
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  have hpM : p ∣ M := Nat.minFac_dvd M
  have hpn : p ∣ n := dvd_trans hpM hdvd_n
  have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpn, hn.2.ne'⟩
  obtain ⟨hmod16, hge97⟩ := prime_dvd_one_add_two_pow_of_eight_dvd (by omega) hd8 hpp hpM
  exact ⟨p, hpmem, hpM, hmod16, hge97⟩

/- ### Section 4: Assembly -/

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R3.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn ha52 hd4 hnot3 hnot5 hodd_card hmod3 hsimple6 hmod3_2
  have h1a_dvd : 1 + 2 ^ n.factorization 2 ∣ n :=
    OMA.R_Erdos1052_erdos_1052_R6_H3_R3.one_add_two_pow_dvd hn
  have hsum_v2 :
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
        n.factorization 2 + 1 :=
    sum_v2_odd_primes hn
  have ha_mod8 : n.factorization 2 % 8 = 4 ∨ 8 ∣ n.factorization 2 := by
    obtain ⟨k, hk⟩ := hd4
    omega
  rcases ha_mod8 with hm4 | hd8
  · have h17p : Nat.Prime 17 := by decide
    have h17_1a : 17 ∣ 1 + 2 ^ n.factorization 2 :=
      seventeen_dvd_one_add_two_pow_of_mod8_four hm4
    have h17dvd : 17 ∣ n := dvd_trans h17_1a h1a_dvd
    have h17m : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h17p, h17dvd, hn.2.ne'⟩
    have h17ev : Even (n.factorization 17) := (hmod3_2 17 h17m (by decide) (by decide)).1
    have h17ge1 : 1 ≤ n.factorization 17 :=
      (h17p.dvd_iff_one_le_factorization hn.2.ne').mp h17dvd
    have h17ge2 : 2 ≤ n.factorization 17 := by
      obtain ⟨k, hk⟩ := h17ev
      omega
    have h289 : 289 ∣ n := by
      have := (h17p.pow_dvd_iff_le_factorization hn.2.ne').mpr h17ge2
      simpa using this
    obtain ⟨h17odd, h17half_dvd, -, -⟩ :=
      half_one_add_even_pow_props hn h17m (by decide) h17ev
    have hq17 := exists_prime_factor_half_seventeen hn h289 h17ev
    have hp8 : ∀ p : ℕ, p.Prime → p ∣ 1 + 2 ^ n.factorization 2 → p % 8 = 1 ∧ 17 ≤ p :=
      fun p hp hd => prime_dvd_one_add_two_pow_of_four_dvd (by omega) hd4 hp hd
    exact (hA1 n hn ha52 hm4 hnot3 hnot5 h1a_dvd h289 h17ev h17half_dvd h17odd hq17 hp8
      hsum_v2 hodd_card hmod3 hsimple6 hmod3_2).trans (le_max_left A1 A2)
  · have ha56 : 56 ≤ n.factorization 2 := by
      obtain ⟨k, hk⟩ := hd8
      omega
    have hnot17 : ¬ 17 ∣ 1 + 2 ^ n.factorization 2 :=
      not_seventeen_dvd_one_add_two_pow_of_eight_dvd hd8
    have hp16 : ∀ p : ℕ, p.Prime → p ∣ 1 + 2 ^ n.factorization 2 → p % 16 = 1 ∧ 97 ≤ p :=
      fun p hp hd => prime_dvd_one_add_two_pow_of_eight_dvd (by omega) hd8 hp hd
    have hex16 := exists_prime_factor_one_add_two_pow_eight hn ha56 hd8
    exact (hA2 n hn ha56 hd8 hnot3 hnot5 hnot17 h1a_dvd hp16 hex16
      hsum_v2 hodd_card hmod3 hsimple6 hmod3_2).trans (le_max_right A1 A2)

end OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R1
