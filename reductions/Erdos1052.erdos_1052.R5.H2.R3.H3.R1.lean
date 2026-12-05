import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3
import Mathlib

-- Reduction Erdos1052.erdos_1052.R5.H2.R3.H3.R1 of step Erdos1052.erdos_1052.R5.H2.R3.H3

/-!
# Odd-Exponent Cyclotomic Cofactor and Mersenne Dichotomy for Repeated Odd Primes

Reduces `Erdos1052.erdos_1052.R5.H2.R3.H3` (the linear prime bound `q ≤ 2 * v_2(n)` for odd primes
`q ≥ 5` dividing a unitary perfect number `n` with odd multiplicity `e = v_q(n) ≥ 3`) by
establishing the exact arithmetic structure of the odd-power cyclotomic cofactor
`C = (1 + q ^ e) / (1 + q)` and splitting on the odd part `ordCompl[2] (1 + q)` of `1 + q`:

1. **Unconditional cyclotomic cofactor invariants**:
   - `(1 + q) * C = 1 + q ^ e`;
   - telescoping recurrence `C(q, 2(k+1)+1) = C(q, 2k+1) + q^(2k+1) * (q - 1)`;
   - `Odd C`, `C % q = 1` (hence `Nat.Coprime C q`), and `q ^ 2 - q + 1 ≤ C` (so `21 ≤ C`);
   - `ordCompl[2] (1 + q) * C ∣ n` (and hence both `ordCompl[2] (1 + q) ∣ n` and `C ∣ n`),
     together with `(1 + q).factorization 2 ≤ padicValNat 2 n + 1`.
2. **Mersenne-base dichotomy (`ordCompl[2] (1 + q) = 1`, `H1`)**:
   - `1 + q = 2 ^ k` with `k = (1 + q).factorization 2`, `3 ≤ k ≤ padicValNat 2 n + 1`, `Odd k`
     (since `3 ∣ 2 ^ (2 m) - 1` cannot divide a prime `q ≥ 5`), `q % 8 = 7`, and `q % 6 = 1`;
   - `C % 6 = 1`, so `C` supplies a prime factor `s ∈ n.primeFactors` with `5 ≤ s` and `s ≠ q`.
3. **Non-Mersenne odd-successor dichotomy (`1 < ordCompl[2] (1 + q)`, `H2`)**:
   - `ordCompl[2] (1 + q)` supplies a strictly smaller odd prime factor `r ∈ n.primeFactors`
     with `r ≠ 2`, `r ≠ q`, `r < q`, and `2 * r ∣ 1 + q`, alongside the odd cofactor `C` with
     `ordCompl[2] (1 + q) * C ∣ n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R1

open Finset
open scoped BigOperators

/-- Mersenne-base odd-exponent repeated prime regime: `q = 2 ^ k - 1` (`ordCompl[2] (1 + q) = 1`,
`3 ≤ k ≤ v_2(n) + 1`, `Odd k`, `q % 8 = 7`) with odd cyclotomic cofactor
`C = (1 + q ^ v_q(n)) / (1 + q)` satisfying `C % 6 = 1`, `q ^ 2 - q + 1 ≤ C`, `C ∣ n`,
`Nat.Coprime C q`, and supplying a prime factor `s ≥ 5` (`s ≠ q`) of `n`. -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A₁ < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n →
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1 →
    ∀ q : ℕ, q.Prime → 5 ≤ q → q ∣ n → 3 ≤ n.factorization q → Odd (n.factorization q) →
      ordCompl[2] (1 + q) = 1 →
      1 + q = 2 ^ (1 + q).factorization 2 →
      3 ≤ (1 + q).factorization 2 →
      Odd ((1 + q).factorization 2) →
      (1 + q).factorization 2 ≤ padicValNat 2 n + 1 →
      q % 8 = 7 →
      (1 + q) * ((1 + q ^ n.factorization q) / (1 + q)) = 1 + q ^ n.factorization q →
      ((1 + q ^ n.factorization q) / (1 + q)) % 6 = 1 →
      q ^ 2 - q + 1 ≤ (1 + q ^ n.factorization q) / (1 + q) →
      (1 + q ^ n.factorization q) / (1 + q) ∣ n →
      Nat.Coprime ((1 + q ^ n.factorization q) / (1 + q)) q →
      (∃ s ∈ n.primeFactors, 5 ≤ s ∧ s ≠ q ∧ s ∣ (1 + q ^ n.factorization q) / (1 + q)) →
      q ≤ 2 * padicValNat 2 n

/-- Non-Mersenne odd-exponent repeated prime regime: `1 < ordCompl[2] (1 + q)`, carrying a
smaller odd prime factor `r ∈ n.primeFactors` (`r ≠ 2`, `r ≠ q`, `r < q`, `2 * r ∣ 1 + q`),
together with the odd cyclotomic cofactor `C = (1 + q ^ v_q(n)) / (1 + q)` satisfying
`Odd C`, `q ^ 2 - q + 1 ≤ C`, `Nat.Coprime C q`, and `ordCompl[2] (1 + q) * C ∣ n`. -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A₂ < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n →
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1 →
    ∀ q : ℕ, q.Prime → 5 ≤ q → q ∣ n → 3 ≤ n.factorization q → Odd (n.factorization q) →
      1 < ordCompl[2] (1 + q) →
      (1 + q).factorization 2 ≤ padicValNat 2 n + 1 →
      (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ q ∧ r < q ∧ 2 * r ∣ 1 + q) →
      (1 + q) * ((1 + q ^ n.factorization q) / (1 + q)) = 1 + q ^ n.factorization q →
      Odd ((1 + q ^ n.factorization q) / (1 + q)) →
      q ^ 2 - q + 1 ≤ (1 + q ^ n.factorization q) / (1 + q) →
      ordCompl[2] (1 + q) * ((1 + q ^ n.factorization q) / (1 + q)) ∣ n →
      (1 + q ^ n.factorization q) / (1 + q) ∣ n →
      Nat.Coprime ((1 + q ^ n.factorization q) / (1 + q)) q →
      q ≤ 2 * padicValNat 2 n

lemma odd_pow_cofactor_mul {q e : ℕ} (he : Odd e) :
    (1 + q) * ((1 + q ^ e) / (1 + q)) = 1 + q ^ e :=
  Nat.mul_div_cancel' (OMA.R_Erdos1052_erdos_1052_R5_H2_R3.one_add_dvd_one_add_odd_pow he)

lemma odd_pow_cofactor_step (q k : ℕ) (hq : 1 ≤ q) :
    (1 + q ^ (2 * (k + 1) + 1)) / (1 + q) =
      (1 + q ^ (2 * k + 1)) / (1 + q) + q ^ (2 * k + 1) * (q - 1) := by
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 1 + q)
  rw [odd_pow_cofactor_mul ⟨k + 1, rfl⟩, mul_add (1 + q), odd_pow_cofactor_mul ⟨k, rfl⟩]
  cases q with
  | zero => omega
  | succ t =>
    simp only [Nat.add_sub_cancel]
    ring

lemma odd_cofactor_of_odd_pow {q e : ℕ} (hq : Odd q) (he : Odd e) :
    Odd ((1 + q ^ e) / (1 + q)) := by
  obtain ⟨t, rfl⟩ := hq
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero =>
    have h1 : 1 + (2 * t + 1) ^ (2 * 0 + 1) = 1 + (2 * t + 1) := by ring
    rw [h1, Nat.div_self (by omega)]
    exact odd_one
  | succ j ih =>
    rw [odd_pow_cofactor_step (2 * t + 1) j (by omega)]
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + (2 * t + 1) ^ (2 * j + 1) * t, ?_⟩
    rw [hm]
    simp only [Nat.add_sub_cancel]
    ring

lemma cofactor_mod_self_eq_one {q e : ℕ} (hq : 2 ≤ q) (he : Odd e) :
    ((1 + q ^ e) / (1 + q)) % q = 1 := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero =>
    have h1 : 1 + q ^ (2 * 0 + 1) = 1 + q := by ring
    rw [h1, Nat.div_self (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  | succ j ih =>
    rw [odd_pow_cofactor_step q j (by omega)]
    have hmul : q ^ (2 * j + 1) * (q - 1) = q * (q ^ (2 * j) * (q - 1)) := by
      rw [pow_succ', mul_assoc]
    rw [hmul, Nat.add_mul_mod_self_left, ih]

lemma cofactor_coprime_base {q e : ℕ} (hq : 2 ≤ q) (he : Odd e) :
    Nat.Coprime ((1 + q ^ e) / (1 + q)) q := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, cofactor_mod_self_eq_one hq he]
  simp

lemma cofactor_ge_sq_sub_add_one {q e : ℕ} (hq : 2 ≤ q) (he3 : 3 ≤ e) (he : Odd e) :
    q ^ 2 - q + 1 ≤ (1 + q ^ e) / (1 + q) := by
  obtain ⟨k, rfl⟩ := he
  have hk : 1 ≤ k := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hmono : ∀ j : ℕ,
      (1 + q ^ (2 * 1 + 1)) / (1 + q) ≤ (1 + q ^ (2 * (j + 1) + 1)) / (1 + q) := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ i ih =>
      rw [odd_pow_cofactor_step q (i + 1) (by omega)]
      exact ih.trans (Nat.le_add_right _ _)
  have hbase : (1 + q ^ (2 * 1 + 1)) / (1 + q) = q ^ 2 - q + 1 := by
    rw [show 2 * 1 + 1 = 2 * (0 + 1) + 1 by rfl, odd_pow_cofactor_step q 0 (by omega)]
    have h1 : 1 + q ^ (2 * 0 + 1) = 1 + q := by ring
    rw [h1, Nat.div_self (by omega), pow_one]
    cases q with
    | zero => omega
    | succ t =>
      simp only [Nat.add_sub_cancel]
      have hsq : (t + 1) ^ 2 = (t + 1) * t + (t + 1) := by ring
      rw [hsq, Nat.add_sub_cancel]
      ring
  exact hbase ▸ hmono m

lemma cofactor_mod_six_eq_one {q e : ℕ} (hq : Odd q) (hq3 : q % 3 = 1) (he : Odd e) :
    ((1 + q ^ e) / (1 + q)) % 6 = 1 := by
  have hq1 : 1 ≤ q := by obtain ⟨t, rfl⟩ := hq; omega
  have h6 : 6 ∣ q - 1 := by obtain ⟨t, rfl⟩ := hq; omega
  obtain ⟨u, hu⟩ := h6
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero =>
    have h1 : 1 + q ^ (2 * 0 + 1) = 1 + q := by ring
    rw [h1, Nat.div_self (by omega)]
  | succ j ih =>
    rw [odd_pow_cofactor_step q j hq1, hu]
    have hmul : q ^ (2 * j + 1) * (6 * u) = 6 * (q ^ (2 * j + 1) * u) := by ring
    rw [hmul, Nat.add_mul_mod_self_left, ih]

lemma two_pow_even_mod_three (m : ℕ) : 2 ^ (2 * m) % 3 = 1 := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add, Nat.mul_mod, ih]
    norm_num

lemma odd_exp_of_mersenne_prime {q k : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (h1q : 1 + q = 2 ^ k) :
    3 ≤ k ∧ Odd k ∧ q % 8 = 7 ∧ q % 6 = 1 := by
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk2 : k ≤ 2 := by omega
    have hpow : 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hk2
    omega
  have hq8 : q % 8 = 7 := by
    have hdvd : 2 ^ 3 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk3
    rw [← h1q] at hdvd
    norm_num at hdvd
    omega
  have hkodd : Odd k := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨m, rfl⟩
    have hm := two_pow_even_mod_three m
    rw [show 2 * m = m + m by omega, ← h1q] at hm
    have h3q : 3 ∣ q := by omega
    have h3eq : 3 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3q
    omega
  have hq6 : q % 6 = 1 := by
    obtain ⟨m, rfl⟩ := hkodd
    have hm := two_pow_even_mod_three m
    have hmod3 : 2 ^ (2 * m + 1) % 3 = 2 := by
      rw [pow_succ, Nat.mul_mod, hm]
    rw [← h1q] at hmod3
    omega
  exact ⟨hk3, hkodd, hq8, hq6⟩

lemma ordCompl_mul_cofactor_dvd {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hqd : q ∣ n) (hodd : Odd (n.factorization q)) :
    ordCompl[2] (1 + q) * ((1 + q ^ n.factorization q) / (1 + q)) ∣ n := by
  have hprod := OMA.R_Erdos1052_erdos_1052_R5.prod_eq_two_mul hn
  have hqm : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqd, hn.2.ne'⟩
  have hfac_dvd : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ hqm
  have hmul_dvd : ordCompl[2] (1 + q) * ((1 + q ^ n.factorization q) / (1 + q)) ∣ 2 * n := by
    calc ordCompl[2] (1 + q) * ((1 + q ^ n.factorization q) / (1 + q))
        ∣ (1 + q) * ((1 + q ^ n.factorization q) / (1 + q)) :=
          Nat.mul_dvd_mul_right (Nat.ordCompl_dvd (1 + q) 2) _
      _ = 1 + q ^ n.factorization q := odd_pow_cofactor_mul hodd
      _ ∣ 2 * n := hfac_dvd
  have hcop_ord : Nat.Coprime (ordCompl[2] (1 + q)) 2 :=
    (Nat.coprime_ordCompl Nat.prime_two (by omega)).symm
  have hcop_cof : Nat.Coprime ((1 + q ^ n.factorization q) / (1 + q)) 2 :=
    (Nat.coprime_two_left.mpr (odd_cofactor_of_odd_pow (hq.odd_of_ne_two (by omega)) hodd)).symm
  exact (hcop_ord.mul_left hcop_cof).dvd_of_dvd_mul_left hmul_dvd

lemma factorization_two_one_add_le {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h1q : 1 + q ∣ 2 * n) :
    (1 + q).factorization 2 ≤ padicValNat 2 n + 1 := by
  have hle : (1 + q).factorization 2 ≤ (2 * n).factorization 2 :=
    (Nat.factorization_le_iff_dvd (by omega) (by have := hn.2; omega)).mpr h1q 2
  rw [Nat.factorization_mul (by norm_num) hn.2.ne', Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_def n Nat.prime_two] at hle
  omega

lemma exists_prime_factor_of_cofactor_mersenne {n q C : ℕ} (hn : 0 < n) (hq : q.Prime)
    (hq5 : 5 ≤ q) (hC6 : C % 6 = 1) (hCge : q ^ 2 - q + 1 ≤ C) (hCn : C ∣ n)
    (hcop : Nat.Coprime C q) :
    ∃ s ∈ n.primeFactors, 5 ≤ s ∧ s ≠ q ∧ s ∣ C := by
  have hC21 : 21 ≤ C := by
    have : 20 + q ≤ q ^ 2 := by nlinarith
    omega
  set s := C.minFac
  have hs_prime : s.Prime := Nat.minFac_prime (by omega)
  have hs_dvd_C : s ∣ C := Nat.minFac_dvd C
  have hs_mem : s ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hs_prime, hs_dvd_C.trans hCn, hn.ne'⟩
  have hs_ne2 : s ≠ 2 := by
    intro h
    rw [h] at hs_dvd_C
    omega
  have hs_ne3 : s ≠ 3 := by
    intro h
    rw [h] at hs_dvd_C
    omega
  have hs_ne4 : s ≠ 4 := by
    intro h
    rw [h] at hs_prime
    norm_num at hs_prime
  have hs5 : 5 ≤ s := by
    have := hs_prime.two_le
    omega
  have hs_neq : s ≠ q := by
    intro h
    rw [h] at hs_dvd_C
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hs_dvd_C dvd_rfl)
  exact ⟨s, hs_mem, hs5, hs_neq, hs_dvd_C⟩

lemma exists_small_odd_prime_factor {n q : ℕ} (hn : 0 < n) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hord_gt1 : 1 < ordCompl[2] (1 + q)) (hord_dvd_n : ordCompl[2] (1 + q) ∣ n) :
    ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ q ∧ r < q ∧ 2 * r ∣ 1 + q := by
  set r := (ordCompl[2] (1 + q)).minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd_m : r ∣ ordCompl[2] (1 + q) := Nat.minFac_dvd _
  have hr_mem : r ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_m.trans hord_dvd_n, hn.ne'⟩
  have hr_ne2 : r ≠ 2 := by
    intro h
    rw [h] at hr_dvd_m
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) hr_dvd_m
  have hr_dvd_1q : r ∣ 1 + q := hr_dvd_m.trans (Nat.ordCompl_dvd (1 + q) 2)
  have hr_neq : r ≠ q := by
    intro h
    rw [h] at hr_dvd_1q
    have hq1 : q ∣ 1 := (Nat.dvd_add_left dvd_rfl).mp hr_dvd_1q
    exact hq.not_dvd_one hq1
  have h2_dvd_1q : 2 ∣ 1 + q := by
    obtain ⟨t, ht⟩ := hq.odd_of_ne_two (by omega)
    omega
  have h2r_dvd : 2 * r ∣ 1 + q :=
    (Nat.coprime_two_left.mpr (hr_prime.odd_of_ne_two hr_ne2)).mul_dvd_of_dvd_of_dvd
      h2_dvd_1q hr_dvd_1q
  have hr_lt_q : r < q := by
    have hle : 2 * r ≤ 1 + q := Nat.le_of_dvd (by omega) h2r_dvd
    have := hr_prime.two_le
    omega
  exact ⟨r, hr_mem, hr_ne2, hr_neq, hr_lt_q, h2r_dvd⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R3.H3 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, fun n hn hgt hseed hcard q hq hq5 hqd he3 hodd _hdvd_pow h1q => ?_⟩
  have ha1 : A1 < padicValNat 2 n := lt_of_le_of_lt (le_max_left A1 A2) hgt
  have ha2 : A2 < padicValNat 2 n := lt_of_le_of_lt (le_max_right A1 A2) hgt
  have hmul_eq : (1 + q) * ((1 + q ^ n.factorization q) / (1 + q)) = 1 + q ^ n.factorization q :=
    odd_pow_cofactor_mul hodd
  have hcof_odd : Odd ((1 + q ^ n.factorization q) / (1 + q)) :=
    odd_cofactor_of_odd_pow (hq.odd_of_ne_two (by omega)) hodd
  have hcof_ge : q ^ 2 - q + 1 ≤ (1 + q ^ n.factorization q) / (1 + q) :=
    cofactor_ge_sq_sub_add_one (by omega) he3 hodd
  have hcof_cop : Nat.Coprime ((1 + q ^ n.factorization q) / (1 + q)) q :=
    cofactor_coprime_base (by omega) hodd
  have hord_mul_dvd : ordCompl[2] (1 + q) * ((1 + q ^ n.factorization q) / (1 + q)) ∣ n :=
    ordCompl_mul_cofactor_dvd hn hq hq5 hqd hodd
  have hcof_dvd : (1 + q ^ n.factorization q) / (1 + q) ∣ n :=
    (dvd_mul_left _ _).trans hord_mul_dvd
  have hord_dvd : ordCompl[2] (1 + q) ∣ n :=
    (dvd_mul_right _ _).trans hord_mul_dvd
  have hval2_le : (1 + q).factorization 2 ≤ padicValNat 2 n + 1 :=
    factorization_two_one_add_le hn h1q
  have hord_pos : 0 < ordCompl[2] (1 + q) := Nat.ordCompl_pos 2 (by omega)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hord_pos) with hord1 | hord_gt1
  · have hord_eq1 : ordCompl[2] (1 + q) = 1 := hord1.symm
    have h1q_pow : 1 + q = 2 ^ (1 + q).factorization 2 := by
      have hdecomp := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
      rw [hord_eq1, mul_one] at hdecomp
      exact hdecomp.symm
    obtain ⟨hk3, hkodd, hq8, hq6⟩ := odd_exp_of_mersenne_prime hq hq5 h1q_pow
    have hcof6 : ((1 + q ^ n.factorization q) / (1 + q)) % 6 = 1 :=
      cofactor_mod_six_eq_one (hq.odd_of_ne_two (by omega)) (by omega) hodd
    have hs := exists_prime_factor_of_cofactor_mersenne hn.2 hq hq5 hcof6 hcof_ge hcof_dvd hcof_cop
    exact hA1 n hn ha1 hseed hcard q hq hq5 hqd he3 hodd hord_eq1 h1q_pow hk3 hkodd hval2_le
      hq8 hmul_eq hcof6 hcof_ge hcof_dvd hcof_cop hs
  · have hr := exists_small_odd_prime_factor hn.2 hq hq5 hord_gt1 hord_dvd
    exact hA2 n hn ha2 hseed hcard q hq hq5 hqd he3 hodd hord_gt1 hval2_le hr hmul_eq hcof_odd
      hcof_ge hord_mul_dvd hcof_dvd hcof_cop

end OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R1
