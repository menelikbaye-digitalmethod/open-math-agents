import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3
import Mathlib

-- Reduction Erdos1052.erdos_1052.R6.H3.R3.H1.R1 of step Erdos1052.erdos_1052.R6.H3.R3.H1

/-!
# Mod-4 5-Adic / 13-Adic Dichotomy and Quadratic-Residue Cofactor Rigidity for `R6.H3.R3.H1`

Reduces `Erdos1052.erdos_1052.R6.H3.R3.H1` (Frei family with `v_2(n) % 4 = 2`, `50 ≤ v_2(n)`,
`¬ 3 ∣ n`, `25 ∣ n`, and `Even (v_5(n))`) by proving unconditionally:

1. **Quadratic-residue mod-4 rigidity**: every odd prime `q ∣ 1 + x ^ 2` satisfies `q % 4 = 1`.
   Applied to `1 + 2 ^ a = 1 + (2 ^ (a / 2)) ^ 2` and `1 + 5 ^ e5 = 1 + (5 ^ (e5 / 2)) ^ 2`,
   every prime factor of `1 + 2 ^ a` or `(1 + 5 ^ e5) / 2` is congruent to `1 (mod 4)`.
2. **Non-5-power theorem for `1 + 2 ^ a`**: for `50 ≤ a` with `a % 4 = 2`, `1 + 2 ^ a` cannot
   be a pure power of `5` (since `5 ^ k ≡ 1 (mod 8)` forces `k = 2 * j`, whence
   `5 ^ j + 1 ∣ 2 ^ a` while `(5 ^ j + 1) % 4 = 2`), yielding a prime `r ∈ n.primeFactors`
   with `r ∣ 1 + 2 ^ a`, `r % 4 = 1`, and `13 ≤ r`.
3. **5-adic unitary cofactor `(1 + 5 ^ e5) / 2`**: divides `n`, is coprime to `30`, and every
   prime factor `q` of `(1 + 5 ^ e5) / 2` lies in `n.primeFactors` with `q % 4 = 1` and `13 ≤ q`.
4. **Mod-4 / 13-adic dichotomy on `e5 = n.factorization 5`**:
   - When `e5 % 4 = 2`: `13 ∣ 1 + 5 ^ e5`, hence `13 ∣ (1 + 5 ^ e5) / 2` and `13 ∣ n`.
   - When `4 ∣ e5`: `4 ≤ e5`, hence `625 ∣ n`, `¬ 13 ∣ 1 + 5 ^ e5`, and `(1 + 5 ^ e5) / 2 ≥ 313`
     admits a prime factor `q ∈ n.primeFactors` with `q % 4 = 1` and `17 ≤ q` (indeed every prime
     factor of `(1 + 5 ^ e5) / 2` satisfies `17 ≤ q`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R1

open Finset
open scoped BigOperators

/-- Branch `e5 % 4 = 2` of `R6.H3.R3.H1`: forces `13 ∣ (1 + 5 ^ v_5(n)) / 2 ∣ n`,
coprimality of `(1 + 5 ^ v_5(n)) / 2` to `30`, `q % 4 = 1 ∧ 13 ≤ q` for all its prime factors,
and a prime `r ≥ 13`, `r ≡ 1 (mod 4)` dividing `1 + 2 ^ v_2(n)`. -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    50 ≤ n.factorization 2 → n.factorization 2 % 4 = 2 →
    ¬ 3 ∣ n → 25 ∣ n → n.factorization 5 % 4 = 2 →
    13 ∣ n → 13 ∣ (1 + 5 ^ n.factorization 5) / 2 →
    (1 + 5 ^ n.factorization 5) / 2 ∣ n →
    Nat.Coprime ((1 + 5 ^ n.factorization 5) / 2) 30 →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 6 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p % 3 = 2 →
      Even (n.factorization p) ∧ (1 + p ^ n.factorization p) % 8 = 2) →
    (∀ q : ℕ, q.Prime → q ∣ (1 + 5 ^ n.factorization 5) / 2 →
      q ∈ n.primeFactors ∧ q % 4 = 1 ∧ 13 ≤ q) →
    (∃ r ∈ n.primeFactors, r ∣ 1 + 2 ^ n.factorization 2 ∧ r % 4 = 1 ∧ 13 ≤ r) →
    n.factorization 2 ≤ A₁

/-- Branch `4 ∣ v_5(n)` of `R6.H3.R3.H1`: forces `625 ∣ n`, `¬ 13 ∣ 1 + 5 ^ v_5(n)`,
coprimality of `(1 + 5 ^ v_5(n)) / 2` to `30`, a prime `q ≥ 17`, `q ≡ 1 (mod 4)` dividing
`(1 + 5 ^ v_5(n)) / 2 ∣ n` (and `17 ≤ q` for all its prime factors), and a prime `r ≥ 13`,
`r ≡ 1 (mod 4)` dividing `1 + 2 ^ v_2(n)`. -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    50 ≤ n.factorization 2 → n.factorization 2 % 4 = 2 →
    ¬ 3 ∣ n → 625 ∣ n → 4 ∣ n.factorization 5 →
    ¬ 13 ∣ 1 + 5 ^ n.factorization 5 →
    (1 + 5 ^ n.factorization 5) / 2 ∣ n →
    Nat.Coprime ((1 + 5 ^ n.factorization 5) / 2) 30 →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 6 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p % 3 = 2 →
      Even (n.factorization p) ∧ (1 + p ^ n.factorization p) % 8 = 2) →
    (∀ q : ℕ, q.Prime → q ∣ (1 + 5 ^ n.factorization 5) / 2 →
      q ∈ n.primeFactors ∧ q % 4 = 1 ∧ 17 ≤ q) →
    (∃ q ∈ n.primeFactors, q ∣ (1 + 5 ^ n.factorization 5) / 2 ∧ q % 4 = 1 ∧ 17 ≤ q) →
    (∃ r ∈ n.primeFactors, r ∣ 1 + 2 ^ n.factorization 2 ∧ r % 4 = 1 ∧ 13 ≤ r) →
    n.factorization 2 ≤ A₂

/- ### Section 1: Quadratic-residue mod-4 rigidity for sums of squares -/

lemma prime_mod_four_eq_one_of_dvd_one_add_sq {q x : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hdvd : q ∣ 1 + x ^ 2) : q % 4 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hzero : ((1 + x ^ 2 : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff (1 + x ^ 2) q).mpr hdvd
  have hsq : (-1 : ZMod q) = (x : ZMod q) * (x : ZMod q) := by
    push_cast at hzero
    linear_combination -hzero
  have hne3 : q % 4 ≠ 3 :=
    ZMod.exists_sq_eq_neg_one_iff.mp ⟨(x : ZMod q), hsq⟩
  obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq2
  omega

lemma prime_ge_thirteen_of_mod4_one_ne_five {q : ℕ}
    (hq : q.Prime) (hm4 : q % 4 = 1) (hne5 : q ≠ 5) : 13 ≤ q := by
  have h2 : 2 ≤ q := hq.two_le
  have hnot9 : ¬ Nat.Prime 9 := by decide
  by_contra hlt
  have hcases : q = 9 := by omega
  exact hnot9 (hcases ▸ hq)

lemma prime_ge_seventeen_of_mod4_one_ne_five_ne_thirteen {q : ℕ}
    (hq : q.Prime) (hm4 : q % 4 = 1) (hne5 : q ≠ 5) (hne13 : q ≠ 13) : 17 ≤ q := by
  have h13 : 13 ≤ q := prime_ge_thirteen_of_mod4_one_ne_five hq hm4 hne5
  omega

/- ### Section 2: Non-5-power obstruction for `1 + 2 ^ a` -/

lemma five_pow_mod_four (j : ℕ) : 5 ^ j % 4 = 1 := by
  induction j with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Nat.mul_mod, ih]

lemma five_pow_two_mul_mod_eight (j : ℕ) : 5 ^ (2 * j) % 8 = 1 := by
  rw [pow_mul]
  induction j with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    norm_num

lemma even_of_five_pow_mod_eight_eq_one {k : ℕ} (hk : 5 ^ k % 8 = 1) : Even k := by
  by_contra hnot
  obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.mp hnot
  have h5 : 5 ^ (2 * j + 1) % 8 = 5 := by
    rw [pow_succ, Nat.mul_mod, five_pow_two_mul_mod_eight j]
  rw [hk] at h5
  norm_num at h5

lemma one_add_two_pow_ne_five_pow {a k : ℕ} (ha : 3 ≤ a) : 1 + 2 ^ a ≠ 5 ^ k := by
  intro heq
  have h8dvd : 8 ∣ 2 ^ a := by
    have hpow : 2 ^ 3 ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha
    simpa using hpow
  have hk8 : 5 ^ k % 8 = 1 := by
    rw [← heq]
    omega
  obtain ⟨j, hj⟩ := even_of_five_pow_mod_eight_eq_one hk8
  have hk2 : k = 2 * j := by omega
  rw [hk2] at heq
  have h5pos : 1 ≤ 5 ^ j := Nat.one_le_pow j 5 (by decide)
  have hprod : (5 ^ j - 1) * (5 ^ j + 1) = 2 ^ a := by
    have hsq : 5 ^ (2 * j) = 5 ^ j * 5 ^ j := by rw [two_mul, pow_add]
    zify [h5pos]
    have hcast : (1 : ℤ) + (2 : ℤ) ^ a = (5 : ℤ) ^ j * (5 : ℤ) ^ j := by
      exact_mod_cast (heq.trans hsq)
    linarith
  have hdvd : 5 ^ j + 1 ∣ 2 ^ a := ⟨5 ^ j - 1, by rw [mul_comm, hprod]⟩
  obtain ⟨t, -, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hmod4 : 2 ^ t % 4 = 2 := by
    rw [← ht]
    have h54 := five_pow_mod_four j
    omega
  have ht1 : t = 1 := by
    by_contra hne1
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have ht0 : t = 0 := by omega
      subst ht0
      norm_num at hmod4
    · have h4dvd : 4 ∣ 2 ^ t := by
        have hpow : 2 ^ 2 ∣ 2 ^ t := Nat.pow_dvd_pow 2 (by omega)
        simpa using hpow
      omega
  subst ht1
  have h5j : 5 ^ j = 1 := by omega
  have hj0 : j = 0 := by
    by_contra hjne
    have : 5 ≤ 5 ^ j := by
      calc
        5 = 5 ^ 1 := by norm_num
        _ ≤ 5 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  subst hj0
  norm_num at heq

lemma exists_prime_ge_thirteen_dvd_one_add_two_pow {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha50 : 50 ≤ n.factorization 2)
    (hamod4 : n.factorization 2 % 4 = 2) :
    ∃ r ∈ n.primeFactors, r ∣ 1 + 2 ^ n.factorization 2 ∧ r % 4 = 1 ∧ 13 ≤ r := by
  set a := n.factorization 2
  set m := 1 + 2 ^ a
  have hm0 : m ≠ 0 := by positivity
  have h5dvd : 5 ∣ m := OMA.R_Erdos1052_erdos_1052_R6_H3_R3.two_pow_mod_five_of_mod4_two hamod4
  have hnot_only5 : ¬ (∀ r ∈ m.primeFactors, r = 5) := by
    intro hall
    have hsub : m.primeFactors ⊆ {5} := by
      intro r hr
      exact Finset.mem_singleton.mpr (hall r hr)
    have h5mem : 5 ∈ m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, h5dvd, hm0⟩
    have hpeq : m.primeFactors = {5} := by
      ext r
      constructor
      · intro hr; exact hsub hr
      · intro hr; rw [Finset.mem_singleton.mp hr]; exact h5mem
    have hself := OMA.R_Erdos1052_erdos_1052_R6_H3_R3.prod_primeFactors_pow_self hm0
    rw [hpeq, Finset.prod_singleton] at hself
    exact one_add_two_pow_ne_five_pow (by omega : 3 ≤ a) hself.symm
  push Not at hnot_only5
  obtain ⟨r, hrmem, hrne5⟩ := hnot_only5
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrmem
  have hrdvd : r ∣ m := Nat.dvd_of_mem_primeFactors hrmem
  have hmdvdn : m ∣ n := OMA.R_Erdos1052_erdos_1052_R6_H3_R3.one_add_two_pow_dvd hn
  have hrn : r ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hrp, dvd_trans hrdvd hmdvdn, hn.2.ne'⟩
  have hrne2 : r ≠ 2 := by
    intro h2
    subst h2
    have h2pow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have h2m : 2 ∣ 1 + 2 ^ a := hrdvd
    omega
  have haeven : a = 2 * (a / 2) := by omega
  have hrdvd_sq : r ∣ 1 + (2 ^ (a / 2)) ^ 2 := by
    have hsq : 1 + (2 ^ (a / 2)) ^ 2 = m := by
      change 1 + (2 ^ (a / 2)) ^ 2 = 1 + 2 ^ a
      rw [← pow_mul, mul_comm, ← haeven]
    rw [hsq]
    exact hrdvd
  have hrm4 : r % 4 = 1 := prime_mod_four_eq_one_of_dvd_one_add_sq hrp hrne2 hrdvd_sq
  have hr13 : 13 ≤ r := prime_ge_thirteen_of_mod4_one_ne_five hrp hrm4 hrne5
  exact ⟨r, hrn, hrdvd, hrm4, hr13⟩

/- ### Section 3: 5-adic unitary cofactor `(1 + 5 ^ e5) / 2` -/

lemma five_mem_and_two_le_factorization {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h25 : 25 ∣ n) :
    5 ∈ n.primeFactors ∧ 2 ≤ n.factorization 5 := by
  have h5p : Nat.Prime 5 := by decide
  have h5dvd : 5 ∣ n := dvd_trans (by decide : 5 ∣ 25) h25
  have h5m : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h5p, h5dvd, hn.2.ne'⟩
  have h5pow : 5 ^ 2 ∣ n := by simpa using h25
  have h2le : 2 ≤ n.factorization 5 := (h5p.pow_dvd_iff_le_factorization hn.2.ne').mp h5pow
  exact ⟨h5m, h2le⟩

lemma half_one_add_five_pow_dvd {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h5m : 5 ∈ n.primeFactors)
    (hmod8 : (1 + 5 ^ n.factorization 5) % 8 = 2) :
    (1 + 5 ^ n.factorization 5) / 2 ∣ n := by
  have hdvd2n : 1 + 5 ^ n.factorization 5 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R6_H3_R3.prod_unitary_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ h5m
  have h2mul : 2 * ((1 + 5 ^ n.factorization 5) / 2) = 1 + 5 ^ n.factorization 5 := by omega
  rw [← h2mul] at hdvd2n
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd2n

lemma coprime_half_one_add_five_pow_thirty {e : ℕ}
    (he2 : 2 ≤ e) (hmod8 : (1 + 5 ^ e) % 8 = 2) (hmod3 : 5 ^ e % 3 = 1) :
    Nat.Coprime ((1 + 5 ^ e) / 2) 30 := by
  have hhalf_dvd : (1 + 5 ^ e) / 2 ∣ 1 + 5 ^ e := ⟨2, by omega⟩
  have hcop2 : Nat.Coprime ((1 + 5 ^ e) / 2) 2 := by
    rw [Nat.coprime_two_right]
    exact ⟨(1 + 5 ^ e) / 4, by omega⟩
  have hcop3 : Nat.Coprime ((1 + 5 ^ e) / 2) 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h3
    have h3' : 3 ∣ 1 + 5 ^ e := dvd_trans h3 hhalf_dvd
    omega
  have hcop5 : Nat.Coprime ((1 + 5 ^ e) / 2) 5 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)]
    intro h5
    have h5' : 5 ∣ 1 + 5 ^ e := dvd_trans h5 hhalf_dvd
    have h5pow : 5 ∣ 5 ^ e := dvd_pow_self 5 (by omega)
    omega
  have hcop6 : Nat.Coprime ((1 + 5 ^ e) / 2) 6 := by
    simpa using hcop2.mul_right hcop3
  simpa using hcop6.mul_right hcop5

lemma prime_of_dvd_half_one_add_five_pow {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h5ev : Even (n.factorization 5))
    (hhalf_dvd_n : (1 + 5 ^ n.factorization 5) / 2 ∣ n)
    (hmod8 : (1 + 5 ^ n.factorization 5) % 8 = 2)
    (hcop30 : Nat.Coprime ((1 + 5 ^ n.factorization 5) / 2) 30) :
    ∀ q : ℕ, q.Prime → q ∣ (1 + 5 ^ n.factorization 5) / 2 →
      q ∈ n.primeFactors ∧ q % 4 = 1 ∧ 13 ≤ q := by
  intro q hqp hqdvd
  have hqn : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hqp, dvd_trans hqdvd hhalf_dvd_n, hn.2.ne'⟩
  have hhalf_dvd : (1 + 5 ^ n.factorization 5) / 2 ∣ 1 + 5 ^ n.factorization 5 := ⟨2, by omega⟩
  have hqdvd_full : q ∣ 1 + 5 ^ n.factorization 5 := dvd_trans hqdvd hhalf_dvd
  have hqne2 : q ≠ 2 := by
    intro h2
    subst h2
    have := Nat.dvd_gcd hqdvd (by decide : 2 ∣ 30)
    rw [hcop30.gcd_eq_one] at this
    omega
  have hqne5 : q ≠ 5 := by
    intro h5
    subst h5
    have := Nat.dvd_gcd hqdvd (by decide : 5 ∣ 30)
    rw [hcop30.gcd_eq_one] at this
    omega
  obtain ⟨m, hm⟩ := h5ev
  have hqdvd_sq : q ∣ 1 + (5 ^ m) ^ 2 := by
    have hsq : 1 + (5 ^ m) ^ 2 = 1 + 5 ^ n.factorization 5 := by
      rw [← pow_mul, mul_comm, two_mul, ← hm]
    rw [hsq]
    exact hqdvd_full
  have hqm4 : q % 4 = 1 := prime_mod_four_eq_one_of_dvd_one_add_sq hqp hqne2 hqdvd_sq
  have hq13 : 13 ≤ q := prime_ge_thirteen_of_mod4_one_ne_five hqp hqm4 hqne5
  exact ⟨hqn, hqm4, hq13⟩

/- ### Section 4: Mod-4 / 13-adic dichotomy on `e5 = n.factorization 5` -/

lemma five_pow_four_mul_mod_thirteen (k : ℕ) : (5 ^ 4) ^ k % 13 = 1 := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    norm_num

lemma thirteen_dvd_one_add_five_pow_of_mod4_two {e : ℕ} (he : e % 4 = 2) :
    13 ∣ 1 + 5 ^ e := by
  have heq : e = 4 * (e / 4) + 2 := by omega
  rw [heq, pow_add, pow_mul]
  have hmod : ((5 ^ 4) ^ (e / 4) * 5 ^ 2) % 13 = 12 := by
    rw [Nat.mul_mod, five_pow_four_mul_mod_thirteen (e / 4)]
    norm_num
  omega

lemma not_thirteen_dvd_one_add_five_pow_of_four_dvd {e : ℕ} (he : 4 ∣ e) :
    ¬ 13 ∣ 1 + 5 ^ e := by
  obtain ⟨k, rfl⟩ := he
  rw [pow_mul]
  have hmod := five_pow_four_mul_mod_thirteen k
  omega

lemma thirteen_dvd_half_one_add_five_pow {e : ℕ}
    (he : e % 4 = 2) (hmod8 : (1 + 5 ^ e) % 8 = 2) :
    13 ∣ (1 + 5 ^ e) / 2 := by
  have h13 : 13 ∣ 1 + 5 ^ e := thirteen_dvd_one_add_five_pow_of_mod4_two he
  have h2mul : 2 * ((1 + 5 ^ e) / 2) = 1 + 5 ^ e := by omega
  rw [← h2mul] at h13
  exact (by decide : Nat.Coprime 13 2).dvd_of_dvd_mul_left h13

lemma exists_prime_ge_seventeen_of_four_dvd {n : ℕ}
    (he4 : 4 ≤ n.factorization 5)
    (hnot13 : ¬ 13 ∣ 1 + 5 ^ n.factorization 5)
    (hmod8 : (1 + 5 ^ n.factorization 5) % 8 = 2)
    (hprim : ∀ q : ℕ, q.Prime → q ∣ (1 + 5 ^ n.factorization 5) / 2 →
      q ∈ n.primeFactors ∧ q % 4 = 1 ∧ 13 ≤ q) :
    (∀ q : ℕ, q.Prime → q ∣ (1 + 5 ^ n.factorization 5) / 2 →
      q ∈ n.primeFactors ∧ q % 4 = 1 ∧ 17 ≤ q) ∧
    (∃ q ∈ n.primeFactors, q ∣ (1 + 5 ^ n.factorization 5) / 2 ∧ q % 4 = 1 ∧ 17 ≤ q) := by
  have hall : ∀ q : ℕ, q.Prime → q ∣ (1 + 5 ^ n.factorization 5) / 2 →
      q ∈ n.primeFactors ∧ q % 4 = 1 ∧ 17 ≤ q := by
    intro q hqp hqdvd
    obtain ⟨hqn, hqm4, hq13⟩ := hprim q hqp hqdvd
    have hqne13 : q ≠ 13 := by
      intro h13
      subst h13
      have hhalf_dvd : (1 + 5 ^ n.factorization 5) / 2 ∣ 1 + 5 ^ n.factorization 5 := ⟨2, by omega⟩
      exact hnot13 (dvd_trans hqdvd hhalf_dvd)
    have hqne5 : q ≠ 5 := by omega
    exact ⟨hqn, hqm4, prime_ge_seventeen_of_mod4_one_ne_five_ne_thirteen hqp hqm4 hqne5 hqne13⟩
  have h625 : 625 ≤ 5 ^ n.factorization 5 := by
    calc
      625 = 5 ^ 4 := by norm_num
      _ ≤ 5 ^ n.factorization 5 := Nat.pow_le_pow_right (by decide) he4
  have hne1 : (1 + 5 ^ n.factorization 5) / 2 ≠ 1 := by omega
  set q := ((1 + 5 ^ n.factorization 5) / 2).minFac
  have hqp : q.Prime := Nat.minFac_prime hne1
  have hqdvd : q ∣ (1 + 5 ^ n.factorization 5) / 2 := Nat.minFac_dvd _
  obtain ⟨hqn, hqm4, hq17⟩ := hall q hqp hqdvd
  exact ⟨hall, q, hqn, hqdvd, hqm4, hq17⟩

/- ### Section 5: Assembly -/

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R3.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn ha50 hamod4 hnot3 h25 h5ev hodd_card hmod3 hsimple6 hmod3_2
  obtain ⟨h5m, h5ge2⟩ := five_mem_and_two_le_factorization hn h25
  have h5mod8 : (1 + 5 ^ n.factorization 5) % 8 = 2 :=
    (hmod3_2 5 h5m (by decide) (by decide)).2
  have h5mod3 : 5 ^ n.factorization 5 % 3 = 1 := hmod3 5 h5m (by decide)
  have hhalf_dvd_n : (1 + 5 ^ n.factorization 5) / 2 ∣ n :=
    half_one_add_five_pow_dvd hn h5m h5mod8
  have hcop30 : Nat.Coprime ((1 + 5 ^ n.factorization 5) / 2) 30 :=
    coprime_half_one_add_five_pow_thirty h5ge2 h5mod8 h5mod3
  have hprim13 := prime_of_dvd_half_one_add_five_pow hn h5ev hhalf_dvd_n h5mod8 hcop30
  have hr := exists_prime_ge_thirteen_dvd_one_add_two_pow hn ha50 hamod4
  have he5_mod4 : n.factorization 5 % 4 = 2 ∨ 4 ∣ n.factorization 5 := by
    obtain ⟨k, hk⟩ := h5ev
    omega
  rcases he5_mod4 with hm2 | hd4
  · have h13half : 13 ∣ (1 + 5 ^ n.factorization 5) / 2 :=
      thirteen_dvd_half_one_add_five_pow hm2 h5mod8
    have h13n : 13 ∣ n := dvd_trans h13half hhalf_dvd_n
    exact (hA1 n hn ha50 hamod4 hnot3 h25 hm2 h13n h13half hhalf_dvd_n hcop30
      hodd_card hmod3 hsimple6 hmod3_2 hprim13 hr).trans (le_max_left A1 A2)
  · have h5ge4 : 4 ≤ n.factorization 5 := by
      obtain ⟨k, hk⟩ := hd4
      omega
    have h625 : 625 ∣ n := by
      have h5p : Nat.Prime 5 := by decide
      have := (h5p.pow_dvd_iff_le_factorization hn.2.ne').mpr h5ge4
      simpa using this
    have hnot13 : ¬ 13 ∣ 1 + 5 ^ n.factorization 5 :=
      not_thirteen_dvd_one_add_five_pow_of_four_dvd hd4
    obtain ⟨hprim17, hq17⟩ := exists_prime_ge_seventeen_of_four_dvd h5ge4 hnot13 h5mod8 hprim13
    exact (hA2 n hn ha50 hamod4 hnot3 h625 hd4 hnot13 hhalf_dvd_n hcop30
      hodd_card hmod3 hsimple6 hmod3_2 hprim17 hq17 hr).trans (le_max_right A1 A2)

end OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R1
