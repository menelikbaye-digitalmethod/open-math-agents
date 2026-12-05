import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R4
import Mathlib

/-!
# Mersenne, Odd-Exponent 2-Adic Invariance, and Even-Exponent Quadratic-Reciprocity Trichotomy (`R5.H2.R4.H2.R1`)

Reduces `Erdos1052.erdos_1052.R5.H2.R4.H2` (excluding large odd prime factors `q > 2 * v_2(n)` of
large 2-adic deficit `b + C < v_2(n)`) by proving unconditionally:

1. **Exact residual 2-adic conservation and odd-part Fermat-seed divisibility**:
   for every unitary perfect `n` and `q ∈ n.primeFactors.erase 2`,
   `∑ p ∈ (n.primeFactors.erase 2).erase q, (1 + p ^ n.factorization p).factorization 2 + (1 + q ^ n.factorization q).factorization 2 = padicValNat 2 n + 1`
   and `1 + 2 ^ padicValNat 2 n ∣ n / 2 ^ padicValNat 2 n`.
2. **Mersenne-branch sharpening (`H1`)**:
   once `4 < padicValNat 2 n`, any simple Mersenne prime `q = 2 ^ b - 1` with
   `2 * padicValNat 2 n + 2 ≤ 2 ^ b` has `5 ≤ b`, `b.Prime`, `Odd b`, `q % 8 = 7`, and exact
   residual 2-adic sum `padicValNat 2 n + 1 - b`.
3. **Odd-exponent 2-adic invariance (`H2`)**:
   when `q` has odd exponent `e = n.factorization q`, `1 + q ^ e = (1 + q) * u` with `u` odd
   (via `odd_pow_add_one_factor`), forcing exact 2-adic invariance
   `(1 + q ^ e).factorization 2 = (1 + q).factorization 2`, `1 + q ∣ 2 * n`, and an odd cofactor
   `M = (1 + q ^ e) / 2 ^ (1 + q).factorization 2` dividing `n / 2 ^ v_2(n)` and coprime to `2 * q`.
4. **Even-exponent quadratic-reciprocity rigidity (`H3`)**:
   when `q` has even exponent `e = n.factorization q ≥ 2`, `(1 + q ^ e) % 8 = 2`, forcing exact
   2-adic valuation `(1 + q ^ e).factorization 2 = 1`, `q ^ 2 ∣ n`, `q < (1 + q ^ e) / 2`,
   `(1 + q ^ e) / 2 ∣ n / 2 ^ v_2(n)`, exact residual 2-adic sum `padicValNat 2 n`, and every
   prime factor `r` of `(1 + q ^ e) / 2` satisfying `r ∣ n ∧ r % 4 = 1 ∧ r ≠ q ∧ r ≠ 2`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R5
open OMA.R_Erdos1052_erdos_1052_R5_H2_R4

/-- Simple Mersenne prime branch: `q = 2 ^ b - 1` with prime odd exponent `b ≥ 5`, `q % 8 = 7`,
large 2-adic deficit `b + C < v_2(n)`, and exact residual 2-adic conservation. -/
def H1 : Prop :=
  ∃ C₁ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A₁ < padicValNat 2 n →
    5 ≤ padicValNat 2 n →
    1 + 2 ^ padicValNat 2 n ∣ n / 2 ^ padicValNat 2 n →
    ∀ q ∈ n.primeFactors.erase 2,
      2 * padicValNat 2 n < q →
      n.factorization q = 1 →
      ((1 + q).factorization 2).Prime →
      5 ≤ (1 + q).factorization 2 →
      Odd ((1 + q).factorization 2) →
      q = 2 ^ (1 + q).factorization 2 - 1 →
      q % 8 = 7 →
      2 * padicValNat 2 n + 2 ≤ 2 ^ (1 + q).factorization 2 →
      (1 + q).factorization 2 + C₁ < padicValNat 2 n →
      (1 + q).factorization 2 + ((n.primeFactors.erase 2).erase q).card ≤
        padicValNat 2 n + 1 →
      ∑ p ∈ (n.primeFactors.erase 2).erase q, (1 + p ^ n.factorization p).factorization 2 +
        (1 + q).factorization 2 = padicValNat 2 n + 1 →
      False

/-- Odd-exponent odd-cofactor branch: `Odd (v_q(n))` yields exact 2-adic invariance
`v_2(1 + q ^ v_q(n)) = v_2(1 + q)`, `1 + q ∣ 2 * n`, and an odd cofactor
`(1 + q ^ v_q(n)) / 2 ^ v_2(1 + q)` dividing `n / 2 ^ v_2(n)` and coprime to `2 * q`. -/
def H2 : Prop :=
  ∃ C₂ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A₂ < padicValNat 2 n →
    5 ≤ padicValNat 2 n →
    1 + 2 ^ padicValNat 2 n ∣ n / 2 ^ padicValNat 2 n →
    ∀ q ∈ n.primeFactors.erase 2,
      2 * padicValNat 2 n < q →
      Odd (n.factorization q) →
      1 + q ∣ 1 + q ^ n.factorization q →
      1 + q ∣ 2 * n →
      (1 + q ^ n.factorization q).factorization 2 = (1 + q).factorization 2 →
      (1 + q).factorization 2 + C₂ < padicValNat 2 n →
      (1 + q).factorization 2 + ((n.primeFactors.erase 2).erase q).card ≤
        padicValNat 2 n + 1 →
      Odd ((1 + q ^ n.factorization q) / 2 ^ (1 + q).factorization 2) →
      (1 + q ^ n.factorization q) / 2 ^ (1 + q).factorization 2 ∣ n / 2 ^ padicValNat 2 n →
      Nat.Coprime ((1 + q ^ n.factorization q) / 2 ^ (1 + q).factorization 2) (2 * q) →
      (∃ r ∈ (n.primeFactors.erase 2).erase q,
        r ∣ (1 + q ^ n.factorization q) / 2 ^ (1 + q).factorization 2 ∧
        2 ^ (1 + q).factorization 2 * r ≤ 1 + q ^ n.factorization q) →
      ∑ p ∈ (n.primeFactors.erase 2).erase q, (1 + p ^ n.factorization p).factorization 2 +
        (1 + q).factorization 2 = padicValNat 2 n + 1 →
      False

/-- Even-exponent quadratic-reciprocity branch: `Even (v_q(n))` forces `q ^ 2 ∣ n`, exact
`v_2(1 + q ^ e) = 1`, `((1 + q ^ e) / 2) % 4 = 1`, `(1 + q ^ e) / 2 ∣ n / 2 ^ v_2(n)`,
every prime divisor `r ∣ (1 + q ^ e) / 2` satisfying `r ∣ n ∧ r % 4 = 1 ∧ r ≠ q ∧ r ≠ 2`,
and exact residual 2-adic sum `padicValNat 2 n`. -/
def H3 : Prop :=
  ∃ C₃ A₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A₃ < padicValNat 2 n →
    5 ≤ padicValNat 2 n →
    1 + 2 ^ padicValNat 2 n ∣ n / 2 ^ padicValNat 2 n →
    ∀ q ∈ n.primeFactors.erase 2,
      2 * padicValNat 2 n < q →
      Even (n.factorization q) →
      2 ≤ n.factorization q →
      q ^ 2 ∣ n →
      (1 + q ^ n.factorization q) % 8 = 2 →
      (1 + q ^ n.factorization q).factorization 2 = 1 →
      1 + C₃ < padicValNat 2 n →
      ((n.primeFactors.erase 2).erase q).card ≤ padicValNat 2 n →
      q < (1 + q ^ n.factorization q) / 2 →
      ((1 + q ^ n.factorization q) / 2) % 4 = 1 →
      (1 + q ^ n.factorization q) / 2 ∣ n / 2 ^ padicValNat 2 n →
      (∀ r : ℕ, r.Prime → r ∣ (1 + q ^ n.factorization q) / 2 →
        r ∣ n ∧ r % 4 = 1 ∧ r ≠ q ∧ r ≠ 2) →
      (∃ r ∈ (n.primeFactors.erase 2).erase q,
        r ∣ (1 + q ^ n.factorization q) / 2 ∧ r % 4 = 1 ∧
        2 * r ≤ 1 + q ^ n.factorization q) →
      ∑ p ∈ (n.primeFactors.erase 2).erase q, (1 + p ^ n.factorization p).factorization 2 =
        padicValNat 2 n →
      False

/- ### Section 1: Exact residual 2-adic conservation and odd-part divisibility -/

lemma odd_dvd_oddPart_of_dvd_two_mul {n d : ℕ} (hd : d ∣ 2 * n) (hodd : Odd d) :
    d ∣ n / 2 ^ padicValNat 2 n := by
  have h2dvd : 2 ^ padicValNat 2 n ∣ n := by
    rw [← Nat.factorization_def n Nat.prime_two]
    exact Nat.ordProj_dvd n 2
  have hmul : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' h2dvd]
  rw [hmul] at hd
  have hcop : Nat.Coprime d (2 ^ (padicValNat 2 n + 1)) :=
    (Nat.coprime_two_right.mpr hodd).pow_right _
  exact hcop.dvd_of_dvd_mul_left hd

lemma one_add_two_pow_dvd_oddPart {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 + 2 ^ padicValNat 2 n ∣ n / 2 ^ padicValNat 2 n := by
  have ha1 : 1 ≤ padicValNat 2 n := one_le_padicValNat_two hn
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn.2.ne'⟩
  have hpad : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  have hdvd : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, hpad]
    exact Finset.dvd_prod_of_mem _ h2mem
  have hodd : Odd (1 + 2 ^ padicValNat 2 n) := by
    have h2e : Even (2 ^ padicValNat 2 n) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨k, hk⟩ := h2e
    exact ⟨k, by omega⟩
  exact odd_dvd_oddPart_of_dvd_two_mul hdvd hodd

lemma sum_v2_erase_q {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors.erase 2) :
    ∑ p ∈ (n.primeFactors.erase 2).erase q, (1 + p ^ n.factorization p).factorization 2 +
      (1 + q ^ n.factorization q).factorization 2 = padicValNat 2 n + 1 := by
  have ha1 : 1 ≤ padicValNat 2 n := one_le_padicValNat_two hn
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn.2.ne'⟩
  have hpad : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  have h2pow_even : Even (2 ^ n.factorization 2) := even_two.pow_of_ne_zero (by omega)
  have hnot2 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    obtain ⟨k, hk⟩ := h2pow_even
    omega
  have hv2_zero : (1 + 2 ^ n.factorization 2).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hnot2
  have hprod := prod_eq_two_mul hn
  have hfac := congrArg (fun m => m.factorization 2) hprod
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self,
    ← Finset.add_sum_erase _ (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem,
    hv2_zero, zero_add,
    ← Finset.add_sum_erase _ (fun p => (1 + p ^ n.factorization p).factorization 2) hq] at hfac
  omega

/- ### Section 2: Odd-exponent 2-adic invariance and even-exponent quadratic reciprocity -/

lemma coprime_one_add_pow_self {p e : ℕ} (he : 1 ≤ e) :
    Nat.Coprime (1 + p ^ e) p := by
  refine Nat.coprime_of_dvd fun r hr h1 h2 => ?_
  have hrp : r ∣ p ^ e := dvd_trans h2 (dvd_pow_self p (by omega))
  exact hr.not_dvd_one ((Nat.dvd_add_left hrp).mp h1)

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

lemma odd_exp_invariance {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors.erase 2) (hodd_e : Odd (n.factorization q)) :
    1 + q ∣ 1 + q ^ n.factorization q ∧
    1 + q ∣ 2 * n ∧
    (1 + q ^ n.factorization q).factorization 2 = (1 + q).factorization 2 ∧
    Odd ((1 + q ^ n.factorization q) / 2 ^ (1 + q).factorization 2) ∧
    (1 + q ^ n.factorization q) / 2 ^ (1 + q).factorization 2 ∣ n / 2 ^ padicValNat 2 n ∧
    Nat.Coprime ((1 + q ^ n.factorization q) / 2 ^ (1 + q).factorization 2) (2 * q) := by
  have hq2 : q ≠ 2 := (Finset.mem_erase.mp hq).1
  have hqm : q ∈ n.primeFactors := (Finset.mem_erase.mp hq).2
  have hqp := Nat.prime_of_mem_primeFactors hqm
  have hq3 : 3 ≤ q := by have := hqp.two_le; omega
  have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hqp.odd_of_ne_two hq2)
  have he1 : 1 ≤ n.factorization q :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hqm))
  obtain ⟨m, hm⟩ := hodd_e
  obtain ⟨u, hu_eq, hu_odd, _⟩ := odd_pow_add_one_factor q hq_odd hq3 m
  rw [← hm] at hu_eq
  have hdvd_self : 1 + q ∣ 1 + q ^ n.factorization q := ⟨u, hu_eq.symm⟩
  have hdvd_prod : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hqm
  have hdvd_2n : 1 + q ∣ 2 * n := dvd_trans hdvd_self hdvd_prod
  have hu_ne0 : u ≠ 0 := by omega
  have hu_not2 : ¬ 2 ∣ u := by omega
  have hv2_eq : (1 + q ^ n.factorization q).factorization 2 = (1 + q).factorization 2 := by
    rw [← hu_eq, Nat.factorization_mul (by positivity) hu_ne0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hu_not2, add_zero]
  set M := 1 + q ^ n.factorization q
  set b := (1 + q).factorization 2
  have h2b_dvd : 2 ^ b ∣ M := by
    rw [← hv2_eq]
    exact Nat.ordProj_dvd M 2
  set oddM := M / 2 ^ b
  have hM_mul : 2 ^ b * oddM = M := Nat.mul_div_cancel' h2b_dvd
  have hoddM_not2 : ¬ 2 ∣ oddM := by
    intro h2
    obtain ⟨t, ht⟩ := h2
    have h2b1 : 2 ^ (b + 1) ∣ M := ⟨t, by rw [← hM_mul, ht, pow_succ]; ring⟩
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h2b1
    change b + 1 ≤ M.factorization 2 at hle
    omega
  have hoddM_odd : Odd oddM := Nat.not_even_iff_odd.mp (fun hev => hoddM_not2 (even_iff_two_dvd.mp hev))
  have hoddM_dvd_M : oddM ∣ M := ⟨2 ^ b, by rw [mul_comm, hM_mul]⟩
  have hoddM_dvd_oddPart : oddM ∣ n / 2 ^ padicValNat 2 n :=
    odd_dvd_oddPart_of_dvd_two_mul (dvd_trans hoddM_dvd_M hdvd_prod) hoddM_odd
  have hcop2 : Nat.Coprime oddM 2 := Nat.coprime_two_right.mpr hoddM_odd
  have hcopq : Nat.Coprime oddM q := (coprime_one_add_pow_self he1).coprime_dvd_left hoddM_dvd_M
  exact ⟨hdvd_self, hdvd_2n, hv2_eq, hoddM_odd, hoddM_dvd_oddPart, hcop2.mul_right hcopq⟩

lemma even_exp_qr_structure {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors.erase 2) (heven : Even (n.factorization q)) :
    2 ≤ n.factorization q ∧
    q ^ 2 ∣ n ∧
    (1 + q ^ n.factorization q) % 8 = 2 ∧
    (1 + q ^ n.factorization q).factorization 2 = 1 ∧
    q < (1 + q ^ n.factorization q) / 2 ∧
    ((1 + q ^ n.factorization q) / 2) % 4 = 1 ∧
    (1 + q ^ n.factorization q) / 2 ∣ n / 2 ^ padicValNat 2 n ∧
    (∀ r : ℕ, r.Prime → r ∣ (1 + q ^ n.factorization q) / 2 →
      r ∣ n ∧ r % 4 = 1 ∧ r ≠ q ∧ r ≠ 2) := by
  have hq2 : q ≠ 2 := (Finset.mem_erase.mp hq).1
  have hqm : q ∈ n.primeFactors := (Finset.mem_erase.mp hq).2
  have hqp := Nat.prime_of_mem_primeFactors hqm
  have hq3 : 3 ≤ q := by have := hqp.two_le; omega
  have he1 : 1 ≤ n.factorization q :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hqm))
  obtain ⟨m, hm⟩ := heven
  have he2 : 2 ≤ n.factorization q := by omega
  have hq2dvd : q ^ 2 ∣ n := (hqp.pow_dvd_iff_le_factorization hn.2.ne').mpr he2
  have hmod8 : (1 + q ^ n.factorization q) % 8 = 2 :=
    one_add_even_pow_mod_eight (hqp.odd_of_ne_two hq2) ⟨m, hm⟩
  set k := (1 + q ^ n.factorization q) / 2
  have hk_mul : 2 * k = 1 + q ^ n.factorization q := by omega
  have hk_mod4 : k % 4 = 1 := by omega
  have hk_odd : Odd k := ⟨k / 2, by omega⟩
  have hk_ne0 : k ≠ 0 := by omega
  have hk_not2 : ¬ 2 ∣ k := by omega
  have hv2 : (1 + q ^ n.factorization q).factorization 2 = 1 := by
    rw [← hk_mul, Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hk_ne0, Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hk_not2, add_zero]
  have hq2_le : q ^ 2 ≤ q ^ n.factorization q := Nat.pow_le_pow_right (by omega) he2
  have h2q_lt : 2 * q < 1 + q ^ 2 := by nlinarith
  have hq_lt_k : q < k := by omega
  have hdvd_prod : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hqm
  have hk_dvd_full : k ∣ 1 + q ^ n.factorization q := ⟨2, by omega⟩
  have hk_dvd_oddPart : k ∣ n / 2 ^ padicValNat 2 n :=
    odd_dvd_oddPart_of_dvd_two_mul (dvd_trans hk_dvd_full hdvd_prod) hk_odd
  have hk_dvd_n : k ∣ n := by
    rw [← hk_mul] at hdvd_prod
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd_prod
  refine ⟨he2, hq2dvd, hmod8, hv2, hq_lt_k, hk_mod4, hk_dvd_oddPart, ?_⟩
  intro r hr hrk
  have hrn : r ∣ n := hrk.trans hk_dvd_n
  have hr_full : r ∣ 1 + q ^ n.factorization q := hrk.trans hk_dvd_full
  have hr_ne_q : r ≠ q := by
    intro hreq
    subst hreq
    have hr_pow : r ∣ r ^ n.factorization r := dvd_pow_self r (by omega)
    exact hr.not_dvd_one ((Nat.dvd_add_left hr_pow).mp hr_full)
  have hr_ne_2 : r ≠ 2 := by
    intro hr2
    subst hr2
    exact hk_not2 hrk
  have hr_mod4 : r % 4 = 1 := by
    haveI : Fact r.Prime := ⟨hr⟩
    have hpow_sq : q ^ n.factorization q = (q ^ m) ^ 2 := by
      rw [hm, ← two_mul, mul_comm, pow_mul]
    have hzero : ((1 + (q ^ m) ^ 2 : ℕ) : ZMod r) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, ← hpow_sq]
      exact hr_full
    have hsq : ((q ^ m : ℕ) : ZMod r) ^ 2 = -1 := by
      push_cast at hzero ⊢
      linear_combination hzero
    have hne3 : r % 4 ≠ 3 :=
      (ZMod.exists_sq_eq_neg_one_iff (p := r)).mp ⟨((q ^ m : ℕ) : ZMod r), by
        simpa [sq] using hsq.symm⟩
    have hrodd : r % 2 = 1 := hr.mod_two_eq_one_iff_ne_two.mpr hr_ne_2
    omega
  exact ⟨hrn, hr_mod4, hr_ne_q, hr_ne_2⟩

/- ### Section 3: Assembly -/

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R5_H2_R4.H2 := by
  rintro ⟨C1, A1, hA1⟩ ⟨C2, A2, hA2⟩ ⟨C3, A3, hA3⟩
  refine ⟨max C1 (max C2 C3), max 4 (max A1 (max A2 A3)), ?_⟩
  intro n hn hgt q hq hlarge hdef hbud hdich
  have ha5 : 5 ≤ padicValNat 2 n := by
    have : 4 < padicValNat 2 n := lt_of_le_of_lt (le_max_left _ _) hgt
    omega
  have hgt1 : A1 < padicValNat 2 n :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hgt
  have hgt2 : A2 < padicValNat 2 n :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hgt
  have hgt3 : A3 < padicValNat 2 n :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hgt
  have hC1 : C1 ≤ max C1 (max C2 C3) := le_max_left _ _
  have hC2 : C2 ≤ max C1 (max C2 C3) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC3 : C3 ≤ max C1 (max C2 C3) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hdvd_2a := one_add_two_pow_dvd_oddPart hn
  have hsum_q := sum_v2_erase_q hn hq
  rcases hdich with ⟨he1, hbP, hq_eq, _, h2b_ge⟩ | ⟨r, hr_mem, hr_dvd, hr_le⟩
  · have hb_ge5 : 5 ≤ (1 + q).factorization 2 := by
      have h12 : 12 ≤ 2 ^ (1 + q).factorization 2 := by omega
      have hge4 : 4 ≤ (1 + q).factorization 2 := by
        by_contra hlt
        have hle3 : (1 + q).factorization 2 ≤ 3 := by omega
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hle3
        omega
      have hne4 : (1 + q).factorization 2 ≠ 4 := fun h4 => by
        rw [h4] at hbP
        exact absurd hbP (by decide)
      omega
    have hb_odd : Odd ((1 + q).factorization 2) := hbP.odd_of_ne_two (by omega)
    have hq_mod8 : q % 8 = 7 := by
      have h8dvd : 8 ∣ 2 ^ (1 + q).factorization 2 := by
        obtain ⟨t, ht⟩ : ∃ t, (1 + q).factorization 2 = t + 3 := ⟨(1 + q).factorization 2 - 3, by omega⟩
        rw [ht, pow_add]
        exact dvd_mul_left 8 (2 ^ t)
      have hpos : 8 ≤ 2 ^ (1 + q).factorization 2 := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (1 + q).factorization 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [he1, pow_one] at hdef hbud hsum_q
    exact hA1 n hn hgt1 ha5 hdvd_2a q hq hlarge he1 hbP hb_ge5 hb_odd hq_eq hq_mod8 h2b_ge
      (by omega) hbud hsum_q
  · rcases Nat.even_or_odd (n.factorization q) with heven | hodd
    · obtain ⟨he2, hq2dvd, hmod8, hv2, hq_lt, hmod4, hhalf_dvd, hqr⟩ :=
        even_exp_qr_structure hn hq heven
      rw [hv2, pow_one] at hr_dvd hr_le
      rw [hv2] at hdef hbud hsum_q
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_erase.mp hr_mem).2).2
      have hr4 : r % 4 = 1 := (hqr r hrp hr_dvd).2.1
      have hcard_le : ((n.primeFactors.erase 2).erase q).card ≤ padicValNat 2 n := by omega
      have hsum_eq : ∑ p ∈ (n.primeFactors.erase 2).erase q, (1 + p ^ n.factorization p).factorization 2 =
          padicValNat 2 n := by omega
      exact hA3 n hn hgt3 ha5 hdvd_2a q hq hlarge heven he2 hq2dvd hmod8 hv2
        (by omega) hcard_le hq_lt hmod4 hhalf_dvd hqr
        ⟨r, hr_mem, hr_dvd, hr4, hr_le⟩ hsum_eq
    · obtain ⟨hdvd_self, hdvd_2n, hv2_eq, hoddM, hoddM_dvd, hcop⟩ :=
        odd_exp_invariance hn hq hodd
      rw [hv2_eq] at hdef hbud hsum_q hr_dvd hr_le
      exact hA2 n hn hgt2 ha5 hdvd_2a q hq hlarge hodd hdvd_self hdvd_2n hv2_eq
        (by omega) hbud hoddM hoddM_dvd hcop ⟨r, hr_mem, hr_dvd, hr_le⟩ hsum_q

end OMA.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R1
