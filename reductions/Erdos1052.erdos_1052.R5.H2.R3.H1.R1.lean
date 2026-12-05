import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3
import Mathlib

-- Reduction Erdos1052.erdos_1052.R5.H2.R3.H1.R1 of step Erdos1052.erdos_1052.R5.H2.R3.H1

/-!
# Mersenne vs. Odd-Successor Dichotomy and 2-Adic Budget for Simple Odd Primes

Reduces `Erdos1052.erdos_1052.R5.H2.R3.H1` (linear prime bound `q ≤ 2 * v_2(n)` for simple odd
primes `q ∥ n` with `5 ≤ q`) by establishing unconditionally:

1. **2-adic budget decomposition & elimination of single-odd-prime unitary perfect numbers**:
   for any simple odd prime `q ∥ n` with `5 ≤ q`, the unitary divisor product forces at least
   two distinct odd prime factors (`2 ≤ ω_odd(n)`, eliminating `n = 2^a * q` since
   `(2^a - 1)(q - 1) > 2`), the sharp 2-adic budget
   `(1 + q).factorization 2 + ω_odd(n) ≤ padicValNat 2 n + 2`, and hence
   `1 ≤ (1 + q).factorization 2 ≤ padicValNat 2 n`.
2. **Odd-part divisibility and coprimality**: `ordCompl[2] (1 + q)` is odd, divides `n`, and is
   coprime to `q`.
3. **Mersenne vs. odd-successor dichotomy on `ordCompl[2] (1 + q)`**:
   - `H1` (`ordCompl[2] (1 + q) = 1`): `q = 2^k - 1` is a Mersenne prime with `k = v_2(1 + q)`,
     `3 ≤ k`, `k.Prime`, `q % 24 = 7`, `k ≤ v_2(n)`, and `k + ω_odd(n) ≤ v_2(n) + 2`.
   - `H2` (`1 < ordCompl[2] (1 + q)`): `ordCompl[2] (1 + q) ∣ n` yields an explicit strictly
     smaller odd prime factor `r ∈ n.primeFactors` (`r ≠ 2`, `r ≠ q`, `r < q`) with
     `2 ^ v_2(1 + q) * r ∣ 1 + q` and `2 * r ∣ 1 + q`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R1

open Finset
open scoped BigOperators

/-- Linear prime bound `q ≤ 2 * v_2(n)` for simple Mersenne primes `q = 2^k - 1` dividing `n`
(`q ∥ n`, `ordCompl[2] (1 + q) = 1`, carrying `1 + q = 2^k`, `3 ≤ k`, `k.Prime`, `q % 24 = 7`,
`k ≤ v_2(n)`, and the 2-adic budget `k + ω_odd(n) ≤ v_2(n) + 2`). -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A₁ < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n →
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1 →
    ∀ q : ℕ, q.Prime → 5 ≤ q → q ∣ n → n.factorization q = 1 →
      1 + q ∣ 2 * n →
      ordCompl[2] (1 + q) = 1 →
      1 + q = 2 ^ (1 + q).factorization 2 →
      3 ≤ (1 + q).factorization 2 →
      ((1 + q).factorization 2).Prime →
      q % 24 = 7 →
      (1 + q).factorization 2 ≤ padicValNat 2 n →
      (1 + q).factorization 2 + (n.primeFactors.filter (fun p => p ≠ 2)).card ≤
        padicValNat 2 n + 2 →
      q ≤ 2 * padicValNat 2 n

/-- Linear prime bound `q ≤ 2 * v_2(n)` for simple non-Mersenne odd primes `q ∥ n`
(`1 < ordCompl[2] (1 + q)`, carrying `Odd (ordCompl[2] (1 + q))`, `ordCompl[2] (1 + q) ∣ n`,
`Nat.Coprime (ordCompl[2] (1 + q)) q`, `1 ≤ v_2(1 + q) ≤ v_2(n)`, the 2-adic budget
`v_2(1 + q) + ω_odd(n) ≤ v_2(n) + 2`, and a strictly smaller odd prime factor
`r ∈ n.primeFactors` with `2 ^ v_2(1 + q) * r ∣ 1 + q` and `2 * r ∣ 1 + q`). -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A₂ < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n →
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1 →
    ∀ q : ℕ, q.Prime → 5 ≤ q → q ∣ n → n.factorization q = 1 →
      1 + q ∣ 2 * n →
      1 < ordCompl[2] (1 + q) →
      Odd (ordCompl[2] (1 + q)) →
      ordCompl[2] (1 + q) ∣ n →
      Nat.Coprime (ordCompl[2] (1 + q)) q →
      1 ≤ (1 + q).factorization 2 →
      (1 + q).factorization 2 ≤ padicValNat 2 n →
      (1 + q).factorization 2 + (n.primeFactors.filter (fun p => p ≠ 2)).card ≤
        padicValNat 2 n + 2 →
      (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ q ∧ r < q ∧
        2 ^ (1 + q).factorization 2 * r ∣ 1 + q ∧ 2 * r ∣ 1 + q) →
      q ≤ 2 * padicValNat 2 n

lemma one_le_two_factorization_one_add {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    1 ≤ (1 + q).factorization 2 := by
  have hodd : Odd q := hq.odd_of_ne_two (by omega)
  have h2dvd : 2 ∣ 1 + q := by
    rw [add_comm, ← even_iff_two_dvd]
    exact hodd.add_one
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2dvd

lemma odd_ordCompl_two_one_add (q : ℕ) :
    Odd (ordCompl[2] (1 + q)) := by
  have hnd : ¬ 2 ∣ ordCompl[2] (1 + q) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  rw [Nat.odd_iff]
  omega

lemma ordCompl_two_one_add_dvd {n q : ℕ} (h1q : 1 + q ∣ 2 * n) :
    ordCompl[2] (1 + q) ∣ n := by
  have hdvd : ordCompl[2] (1 + q) ∣ 2 * n := (Nat.ordCompl_dvd (1 + q) 2).trans h1q
  have hcop : Nat.Coprime (ordCompl[2] (1 + q)) 2 :=
    (Nat.coprime_two_left.mpr (odd_ordCompl_two_one_add q)).symm
  exact hcop.dvd_of_dvd_mul_left hdvd

lemma coprime_ordCompl_two_one_add_self (q : ℕ) :
    Nat.Coprime (ordCompl[2] (1 + q)) q := by
  refine Nat.coprime_of_dvd fun p hp hp1 hp2 => ?_
  have hp1q : p ∣ 1 + q := hp1.trans (Nat.ordCompl_dvd (1 + q) 2)
  have h1 : p ∣ 1 := by
    have hsub := Nat.dvd_sub hp1q hp2
    simpa [Nat.add_sub_cancel] using hsub
  exact hp.not_dvd_one h1

lemma two_factorization_one_add_add_card_odd_le {n q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqn : q ∣ n) (hfq : n.factorization q = 1) :
    (1 + q).factorization 2 + (n.primeFactors.filter (fun p => p ≠ 2)).card ≤
      padicValNat 2 n + 2 := by
  set S := n.primeFactors.filter (fun p => p ≠ 2)
  have hpos : 0 < n := hn.2
  have hqS : q ∈ S := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hq, hqn, hpos.ne'⟩, by omega⟩
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R5.prod_eq_two_mul hn
  have hSdvd : (∏ p ∈ S, (1 + p ^ n.factorization p)) ∣ 2 * n := by
    rw [← hbal]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hsplit : ∏ p ∈ S, (1 + p ^ n.factorization p) =
      (1 + q) * ∏ p ∈ S.erase q, (1 + p ^ n.factorization p) := by
    rw [← Finset.mul_prod_erase S (fun p => 1 + p ^ n.factorization p) hqS, hfq, pow_one]
  have hev : ∀ p ∈ S.erase q, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpS : p ∈ S := Finset.mem_of_mem_erase hp
    obtain ⟨hpm, hp2⟩ := Finset.mem_filter.mp hpS
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hpm).odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact hpo.pow.add_one
  have hrest : 2 ^ (S.erase q).card ∣ ∏ p ∈ S.erase q, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  have hq2 : 2 ^ (1 + q).factorization 2 ∣ 1 + q := Nat.ordProj_dvd (1 + q) 2
  have hpow_dvd : 2 ^ ((1 + q).factorization 2 + (S.erase q).card) ∣ 2 * n := by
    rw [pow_add]
    exact (mul_dvd_mul hq2 hrest).trans (by rw [← hsplit]; exact hSdvd)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hpow_dvd
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hle
  have hcard_erase : (S.erase q).card + 1 = S.card := by
    rw [Finset.card_erase_of_mem hqS]
    have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨q, hqS⟩
    omega
  omega

lemma two_le_card_odd_primeFactors_of_simple_prime {n q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqn : q ∣ n) (hfq : n.factorization q = 1) :
    2 ≤ (n.primeFactors.filter (fun p => p ≠ 2)).card := by
  set S := n.primeFactors.filter (fun p => p ≠ 2)
  have hpos : 0 < n := hn.2
  have hqS : q ∈ S := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hq, hqn, hpos.ne'⟩, by omega⟩
  have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨q, hqS⟩
  by_contra hlt
  have hcard1 : S.card = 1 := by omega
  have hS_eq : S = {q} := by
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard1
    have hqr : q = r := by simpa [hr] using hqS
    simpa [hqr] using hr
  have ha1 : 1 ≤ padicValNat 2 n := OMA.R_Erdos1052_erdos_1052_R5.one_le_padicValNat_two hn
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hpf_eq : n.primeFactors = {2, q} := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hp
      by_cases h2 : p = 2
      · exact Or.inl h2
      · right
        have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp, h2⟩
        simpa [hS_eq] using hpS
    · rintro (rfl | rfl)
      · exact h2mem
      · exact Nat.mem_primeFactors.mpr ⟨hq, hqn, hpos.ne'⟩
  have h2neq : (2 : ℕ) ≠ q := by omega
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    OMA.R_Erdos1052_erdos_1052_R5.prod_primeFactors_pow_self hpos.ne'
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R5.prod_eq_two_mul hn
  rw [hpf_eq, Finset.prod_pair h2neq, hfq, pow_one] at hself hbal
  have ha_ge1 : 1 ≤ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact ha1
  have hpow2 : 2 ≤ 2 ^ n.factorization 2 := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) ha_ge1
  nlinarith

lemma two_factorization_one_add_le_padicValNat_two {n q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqn : q ∣ n) (hfq : n.factorization q = 1) :
    (1 + q).factorization 2 ≤ padicValNat 2 n := by
  have hsum := two_factorization_one_add_add_card_odd_le hn hq hq5 hqn hfq
  have hcard := two_le_card_odd_primeFactors_of_simple_prime hn hq hq5 hqn hfq
  omega

lemma mersenne_exponent_ge_three {q k : ℕ} (hq5 : 5 ≤ q) (heq : 1 + q = 2 ^ k) :
    3 ≤ k := by
  by_contra hlt
  have hk2 : k ≤ 2 := by omega
  have hpow : 2 ^ k ≤ 4 := by
    calc 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hk2
      _ = 4 := by norm_num
  omega

lemma mersenne_exponent_prime {q k : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (heq : 1 + q = 2 ^ k) :
    k.Prime := by
  have hk3 : 3 ≤ k := mersenne_exponent_ge_three hq5 heq
  rw [Nat.prime_def_lt']
  refine ⟨by omega, fun m hm2 hmk hmd => ?_⟩
  obtain ⟨t, rfl⟩ := hmd
  have hsub : 2 ^ m - 1 ∣ (2 ^ m) ^ t - 1 ^ t := Nat.sub_dvd_pow_sub_pow (2 ^ m) 1 t
  rw [one_pow, ← pow_mul] at hsub
  have hqeq : 2 ^ (m * t) - 1 = q := by omega
  rw [hqeq] at hsub
  rcases hq.eq_one_or_self_of_dvd _ hsub with h1 | hself
  · have h4 : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
    omega
  · have hlt : 2 ^ m < 2 ^ (m * t) := Nat.pow_lt_pow_right (by norm_num) hmk
    omega

lemma mersenne_prime_mod_24 {q k : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (heq : 1 + q = 2 ^ k) :
    q % 24 = 7 := by
  have hk3 : 3 ≤ k := mersenne_exponent_ge_three hq5 heq
  have hkp : k.Prime := mersenne_exponent_prime hq hq5 heq
  have hkodd : Odd k := hkp.odd_of_ne_two (by omega)
  obtain ⟨j, hj⟩ := hkodd
  have hj1 : 1 ≤ j := by omega
  have h4mod : ∀ t : ℕ, 4 ^ t % 3 = 1 := by
    intro t
    induction t with
    | zero => simp
    | succ r ih => rw [pow_succ, Nat.mul_mod, ih]
  have hpow : 2 ^ k = 8 * 4 ^ (j - 1) := by
    have hk_eq : k = 3 + 2 * (j - 1) := by omega
    rw [hk_eq, pow_add, pow_mul]
    norm_num
  have hmod24 : 2 ^ k % 24 = 8 := by
    rw [hpow, show (24 : ℕ) = 8 * 3 by norm_num, Nat.mul_mod_mul_left, h4mod (j - 1)]
  omega

lemma exists_smaller_odd_prime_factor_of_one_lt_ordCompl {n q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime) (hq5 : 5 ≤ q)
    (h1q : 1 + q ∣ 2 * n) (hm : 1 < ordCompl[2] (1 + q)) :
    ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ q ∧ r < q ∧
      2 ^ (1 + q).factorization 2 * r ∣ 1 + q ∧ 2 * r ∣ 1 + q := by
  set m := ordCompl[2] (1 + q)
  set r := m.minFac
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrm : r ∣ m := Nat.minFac_dvd m
  have hmn : m ∣ n := ordCompl_two_one_add_dvd h1q
  have hrn : r ∣ n := hrm.trans hmn
  have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrn, hn.2.ne'⟩
  have hmodd : Odd m := odd_ordCompl_two_one_add q
  have hr2 : r ≠ 2 := by
    intro h
    rw [h] at hrm
    obtain ⟨t, ht⟩ := hmodd
    obtain ⟨s, hs⟩ := hrm
    omega
  have hrq : r ≠ q := by
    intro h
    rw [h] at hrm
    have hcop : Nat.Coprime m q := coprime_ordCompl_two_one_add_self q
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hrm dvd_rfl)
  have hmul_eq : 2 ^ (1 + q).factorization 2 * m = 1 + q :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hpowr : 2 ^ (1 + q).factorization 2 * r ∣ 1 + q :=
    (mul_dvd_mul_left (2 ^ (1 + q).factorization 2) hrm).trans (by rw [hmul_eq])
  have hk1 : 1 ≤ (1 + q).factorization 2 := one_le_two_factorization_one_add hq hq5
  have h2dvd_pow : 2 ∣ 2 ^ (1 + q).factorization 2 := by
    have : 2 ^ 1 ∣ 2 ^ (1 + q).factorization 2 := Nat.pow_dvd_pow 2 hk1
    simpa using this
  have h2r : 2 * r ∣ 1 + q := (mul_dvd_mul_right h2dvd_pow r).trans hpowr
  have hrlt : r < q := by
    have hle : 2 * r ≤ 1 + q := Nat.le_of_dvd (by omega) h2r
    omega
  exact ⟨r, hrmem, hr2, hrq, hrlt, hpowr, h2r⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R3.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, fun n hn hgt hseed hcard q hq hq5 hqn hfq h1q => ?_⟩
  have ha1 : A1 < padicValNat 2 n := lt_of_le_of_lt (le_max_left A1 A2) hgt
  have ha2 : A2 < padicValNat 2 n := lt_of_le_of_lt (le_max_right A1 A2) hgt
  have hk1 : 1 ≤ (1 + q).factorization 2 := one_le_two_factorization_one_add hq hq5
  have hkle : (1 + q).factorization 2 ≤ padicValNat 2 n :=
    two_factorization_one_add_le_padicValNat_two hn hq hq5 hqn hfq
  have hbud : (1 + q).factorization 2 + (n.primeFactors.filter (fun p => p ≠ 2)).card ≤
      padicValNat 2 n + 2 :=
    two_factorization_one_add_add_card_odd_le hn hq hq5 hqn hfq
  have hmpos : 1 ≤ ordCompl[2] (1 + q) := by
    have hodd := odd_ordCompl_two_one_add q
    obtain ⟨t, ht⟩ := hodd
    omega
  rcases eq_or_lt_of_le hmpos with hm1 | hmlt
  · have hm_eq : ordCompl[2] (1 + q) = 1 := hm1.symm
    have heq : 1 + q = 2 ^ (1 + q).factorization 2 := by
      have hmul := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
      rw [hm_eq, mul_one] at hmul
      exact hmul.symm
    exact hA1 n hn ha1 hseed hcard q hq hq5 hqn hfq h1q hm_eq heq
      (mersenne_exponent_ge_three hq5 heq)
      (mersenne_exponent_prime hq hq5 heq)
      (mersenne_prime_mod_24 hq hq5 heq)
      hkle hbud
  · exact hA2 n hn ha2 hseed hcard q hq hq5 hqn hfq h1q hmlt
      (odd_ordCompl_two_one_add q)
      (ordCompl_two_one_add_dvd h1q)
      (coprime_ordCompl_two_one_add_self q)
      hk1 hkle hbud
      (exists_smaller_odd_prime_factor_of_one_lt_ordCompl hn hq hq5 h1q hmlt)

end OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R1
