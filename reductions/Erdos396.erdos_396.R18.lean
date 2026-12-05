import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R18 of Erdős Problem 396

/-!
# Gauss–Legendre Odd Double-Factorial Quotient and Automatic Binary-Progression Clearance (`R18`)

We reduce Erdős Problem 396 via the exact Gauss–Legendre odd double-factorial factorization of the
central binomial coefficient:

1. **Exact Odd Double-Factorial Identity & Binary Carry Floor (`H1`)**:
   - for all `n : ℕ`, `n! * centralBinom n = 2 ^ n * ∏_{j ∈ range n} (2 * j + 1)`, separating the
     `2`-adic part `2 ^ n` cleanly from the purely odd product `(2 * n - 1)!!`;
   - whenever `2 ^ B ∣ n + 1`, every binary scale `1 ≤ j ≤ B` carries (`2 ^ B ∣ centralBinom n`).
2. **Exact Odd-Prime Double-Factorial Reduction & Automatic `2 ^ (k + 1) ∣ n + 1` Binary Clearance**:
   from `H1` we prove unconditionally:
   - `(n!).factorization 2 + (n.centralBinom).factorization 2 = n`, so binary divisibility at `p = 2`
     is equivalent to `(n.descFactorial (k + 1)).factorization 2 + (n!).factorization 2 ≤ n`, and
     holds **automatically** whenever `2 ^ (k + 1) ∣ n + 1`!
   - for every odd prime `p ≠ 2`, `(n!).factorization p + (n.centralBinom).factorization p =
     ∑_{j ∈ range n} (2 * j + 1).factorization p`, reducing `n.descFactorial (k + 1) ∣ n.centralBinom`
     losslessly to odd-prime valuation bounds against `∏_{j ∈ range n} (2 * j + 1)`.
-/

namespace OMA.R_Erdos396_erdos_396_R18

open Finset
open scoped BigOperators

/-- Gauss–Legendre odd double-factorial factorization `n! * centralBinom n = 2 ^ n * ∏_{j < n} (2j + 1)`
and exact binary carry divisibility `2 ^ B ∣ n + 1 → 2 ^ B ∣ centralBinom n`. -/
def H1 : Prop :=
  (∀ n : ℕ, n.factorial * n.centralBinom = 2 ^ n * ∏ j ∈ Finset.range n, (2 * j + 1)) ∧
  (∀ B n : ℕ, 2 ^ B ∣ n + 1 → 2 ^ B ∣ n.centralBinom)

/-- Equivalent odd double-factorial core equipped with automatic binary clearance along any
progression `2 ^ (k + 1) ∣ n + 1`. -/
def H2 : Prop :=
  ∀ k : ℕ,
    (∀ n : ℕ, k < n → 2 ^ (k + 1) ∣ n + 1 →
      (n.descFactorial (k + 1)).factorization 2 + (n.factorial).factorization 2 ≤ n) →
    ∃ n : ℕ,
      k < n ∧
      (n.descFactorial (k + 1)).factorization 2 + (n.factorial).factorization 2 ≤ n ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n.descFactorial (k + 1) →
        (n.descFactorial (k + 1)).factorization p + (n.factorial).factorization p ≤
          ∑ j ∈ Finset.range n, (2 * j + 1).factorization p

lemma descFactorial_ne_zero_of_le {n m : ℕ} (h : m ≤ n) : n.descFactorial m ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ]
    exact mul_ne_zero (by omega) (ih (by omega))

lemma descFactorial_factorization_eq_sum {n m : ℕ} (h : m ≤ n) (p : ℕ) :
    (n.descFactorial m).factorization p = ∑ i ∈ Finset.range m, (n - i).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Finset.sum_range_succ, ← ih (by omega),
      Nat.factorization_mul (by omega) (descFactorial_ne_zero_of_le (by omega)),
      Finsupp.coe_add, Pi.add_apply, Nat.add_comm]

lemma factorial_factorization_eq_sum (m p : ℕ) :
    (Nat.factorial m).factorization p = ∑ i ∈ Finset.range m, (i + 1).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Finset.sum_range_succ, ← ih,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero m),
      Finsupp.coe_add, Pi.add_apply, Nat.add_comm]

lemma valuation_sub_eq_of_pow_dvd {p k n i : ℕ} (hp : p.Prime)
    (hik : i ≤ k) (hkn : k < n) (hdvd : p ^ (k + 1) ∣ n + 1) :
    (n - i).factorization p = (i + 1).factorization p := by
  have hilt : i + 1 < p ^ (k + 1) := by
    have h1 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le (k + 1)
    omega
  have hb_lt : (i + 1).factorization p < k + 1 := by
    by_contra hge
    have hd : p ^ (k + 1) ∣ i + 1 :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    have hle : p ^ (k + 1) ≤ i + 1 := Nat.le_of_dvd (by omega) hd
    omega
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  have hdvd_b : p ^ ((i + 1).factorization p) ∣ (n - i) + (i + 1) :=
    hsum ▸ (pow_dvd_pow p (by omega)).trans hdvd
  have hdvd_b1 : p ^ ((i + 1).factorization p + 1) ∣ (n - i) + (i + 1) :=
    hsum ▸ (pow_dvd_pow p (by omega)).trans hdvd
  have hi_b : p ^ ((i + 1).factorization p) ∣ i + 1 :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
  have hni_b : p ^ ((i + 1).factorization p) ∣ n - i :=
    (Nat.dvd_add_iff_left hi_b).mpr hdvd_b
  have hle1 : (i + 1).factorization p ≤ (n - i).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mp hni_b
  have hle2 : (n - i).factorization p ≤ (i + 1).factorization p := by
    by_contra hgt
    have hni_b1 : p ^ ((i + 1).factorization p + 1) ∣ n - i :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    have hi_b1 : p ^ ((i + 1).factorization p + 1) ∣ i + 1 :=
      (Nat.dvd_add_iff_right hni_b1).mpr hdvd_b1
    have hbad : (i + 1).factorization p + 1 ≤ (i + 1).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp hi_b1
    omega
  exact le_antisymm hle2 hle1

lemma odd_double_fac_factorization_two (n : ℕ) :
    (∏ j ∈ Finset.range n, (2 * j + 1)).factorization 2 = 0 := by
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  exact Nat.factorization_eq_zero_of_not_dvd (by omega)

lemma two_adic_sum_eq (h_df : ∀ m : ℕ, m.factorial * m.centralBinom =
    2 ^ m * ∏ j ∈ Finset.range m, (2 * j + 1)) (n : ℕ) :
    (n.factorial).factorization 2 + (n.centralBinom).factorization 2 = n := by
  have heq := congrArg (fun x => x.factorization 2) (h_df n)
  have hcb_nz : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hprod_nz : (∏ j ∈ Finset.range n, (2 * j + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  rw [Nat.factorization_mul (Nat.factorial_ne_zero n) hcb_nz, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) hprod_nz, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    odd_double_fac_factorization_two, add_zero] at heq
  exact heq

lemma odd_prime_sum_eq (h_df : ∀ m : ℕ, m.factorial * m.centralBinom =
    2 ^ m * ∏ j ∈ Finset.range m, (2 * j + 1)) (n : ℕ) {p : ℕ} (hp2 : p ≠ 2) :
    (n.factorial).factorization p + (n.centralBinom).factorization p =
      ∑ j ∈ Finset.range n, (2 * j + 1).factorization p := by
  have heq := congrArg (fun x => x.factorization p) (h_df n)
  have hcb_nz : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hprod_nz : (∏ j ∈ Finset.range n, (2 * j + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have h2pow_p : (2 ^ n).factorization p = 0 := by
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply, if_neg hp2.symm]
  rw [Nat.factorization_mul (Nat.factorial_ne_zero n) hcb_nz, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) hprod_nz, Finsupp.add_apply,
    h2pow_p, zero_add, Nat.factorization_prod (fun _ _ => by positivity),
    Finsupp.finsetSum_apply] at heq
  exact heq

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨h_df, h_2carry⟩ h2 k
  have hbin_auto : ∀ n : ℕ, k < n → 2 ^ (k + 1) ∣ n + 1 →
      (n.descFactorial (k + 1)).factorization 2 + (n.factorial).factorization 2 ≤ n := by
    intro n hkn hd2
    have hcb_2 : 2 ^ (k + 1) ∣ n.centralBinom := h_2carry (k + 1) n hd2
    have hcb_ge : k + 1 ≤ (n.centralBinom).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').mp hcb_2
    have hdf_eq : (n.descFactorial (k + 1)).factorization 2 =
        ((k + 1).factorial).factorization 2 := by
      rw [descFactorial_factorization_eq_sum (by omega), factorial_factorization_eq_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      exact valuation_sub_eq_of_pow_dvd Nat.prime_two
        (by have := Finset.mem_range.mp hi; omega) hkn hd2
    have hk1_le : ((k + 1).factorial).factorization 2 ≤ k + 1 := by
      have hs := two_adic_sum_eq h_df (k + 1)
      omega
    have hns := two_adic_sum_eq h_df n
    omega
  obtain ⟨n, hkn, hbin_n, hodd_n⟩ := h2 k hbin_auto
  refine ⟨n, ?_⟩
  have hdf_nz : n.descFactorial (k + 1) ≠ 0 := descFactorial_ne_zero_of_le (by omega)
  have hcb_nz : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd hdf_nz hcb_nz]
  intro p
  by_cases hpP : p.Prime
  · by_cases hp2 : p = 2
    · subst hp2
      have hns := two_adic_sum_eq h_df n
      omega
    · by_cases hpdvd : p ∣ n.descFactorial (k + 1)
      · have hos := odd_prime_sum_eq h_df n hp2
        have hle := hodd_n p hpP hp2 hpdvd
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd]
        exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hpP]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R18
