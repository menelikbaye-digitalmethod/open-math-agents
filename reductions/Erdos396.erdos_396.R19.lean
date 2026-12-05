import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R19 of Erdős Problem 396

/-!
# Downward Central-Binomial Telescoping and Shifted Exponent-Doubling (`R19`)

We reduce Erdős Problem 396 via the `(k + 1)`-step downward recurrence telescoping of the central
binomial coefficient:

1. **Exact Downward Telescoping & Large-Prime Coprimality (`H1`)**:
   - for all `m ≤ n`,
     `n.descFactorial m * n.centralBinom =
       2 ^ m * (∏ i ∈ range m, (2 * (n - i) - 1)) * (n - m).centralBinom`;
   - for every prime `p > 2 * k + 2` dividing `n.descFactorial (k + 1)` (`k < n`), `p` is odd and
     strictly exceeds `|2 * i - 2 * i₀ + 1| ≤ 2 * k + 1`, so `p` is coprime to
     `2 ^ (k + 1) * ∏_{i ≤ k} (2 * (n - i) - 1)`.
2. **Exact Shifted Exponent-Doubling (`p ^ (2 * v_p(n^{\underline{k+1}})) ∣ (n - k - 1).centralBinom`)**:
   from `H1` we prove unconditionally that for every prime `p > 2 * k + 2` dividing
   `n.descFactorial (k + 1)`,
   `(n.descFactorial (k + 1)).factorization p + (n.centralBinom).factorization p =
     ((n - (k + 1)).centralBinom).factorization p`,
   making `(n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p` equivalent
   to **exponent doubling** `2 * (n.descFactorial (k + 1)).factorization p ≤
   ((n - (k + 1)).centralBinom).factorization p`! Together with automatic small-prime valuation
   transfer along `p ^ (k + 1) ∣ n + 1`, this separates finite primes `p ≤ 2 * k + 2` cleanly from
   shifted square-divisibility above `2 * k + 2`.
-/

namespace OMA.R_Erdos396_erdos_396_R19

open Finset
open scoped BigOperators

/-- `(m)`-step downward central-binomial telescoping identity and coprimality of every prime
`p > 2 * k + 2` dividing `n.descFactorial (k + 1)` with the odd transition factor
`2 ^ (k + 1) * ∏_{i ≤ k} (2 * (n - i) - 1)`. -/
def H1 : Prop :=
  (∀ m n : ℕ, m ≤ n →
    n.descFactorial m * n.centralBinom =
      2 ^ m * (∏ i ∈ Finset.range m, (2 * (n - i) - 1)) * (n - m).centralBinom) ∧
  (∀ k n p : ℕ, k < n → p.Prime → 2 * k + 2 < p → p ∣ n.descFactorial (k + 1) →
    Nat.Coprime p (2 ^ (k + 1) * ∏ i ∈ Finset.range (k + 1), (2 * (n - i) - 1)))

/-- Equivalent shifted exponent-doubling core equipped with exact small-prime progression valuation
matching `(n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p` whenever
`p ^ (k + 1) ∣ n + 1`. -/
def H2 : Prop :=
  ∀ k : ℕ,
    (∀ p n : ℕ, p.Prime → k < n → p ^ (k + 1) ∣ n + 1 →
      (n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p) →
    ∃ n : ℕ,
      k < n ∧
      (∀ p : ℕ, p.Prime → p ≤ 2 * k + 2 →
        (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) ∧
      (∀ p : ℕ, p.Prime → 2 * k + 2 < p → p ∣ n.descFactorial (k + 1) →
        p ^ (2 * (n.descFactorial (k + 1)).factorization p) ∣ (n - (k + 1)).centralBinom)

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

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨h_tele, h_cop⟩ h2 k
  have hsmall_prog : ∀ p n : ℕ, p.Prime → k < n → p ^ (k + 1) ∣ n + 1 →
      (n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p := by
    intro p n hp hkn hd
    rw [descFactorial_factorization_eq_sum (by omega), factorial_factorization_eq_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact valuation_sub_eq_of_pow_dvd hp (by have := Finset.mem_range.mp hi; omega) hkn hd
  obtain ⟨n, hkn, hsmall_n, hlarge_n⟩ := h2 k hsmall_prog
  refine ⟨n, ?_⟩
  have hdf_nz : n.descFactorial (k + 1) ≠ 0 := descFactorial_ne_zero_of_le (by omega)
  have hcb_nz : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd hdf_nz hcb_nz]
  intro p
  by_cases hpP : p.Prime
  · by_cases hple : p ≤ 2 * k + 2
    · exact hsmall_n p hpP hple
    · push Not at hple
      by_cases hpdvd : p ∣ n.descFactorial (k + 1)
      · have htele_eq := h_tele (k + 1) n (by omega)
        have hcop_p := h_cop k n p hkn hpP hple hpdvd
        have hnot_trans : ¬ p ∣ 2 ^ (k + 1) * ∏ i ∈ Finset.range (k + 1), (2 * (n - i) - 1) :=
          hpP.coprime_iff_not_dvd.mp hcop_p
        have htrans_pos : 0 < 2 ^ (k + 1) * ∏ i ∈ Finset.range (k + 1), (2 * (n - i) - 1) := by
          refine mul_pos (by positivity) (Finset.prod_pos fun i hi => ?_)
          have hi_lt := Finset.mem_range.mp hi
          omega
        have hsh_nz : (n - (k + 1)).centralBinom ≠ 0 := (Nat.centralBinom_pos _).ne'
        have hfac_eq := congrArg (fun x => x.factorization p) htele_eq
        rw [Nat.factorization_mul hdf_nz hcb_nz, Finsupp.add_apply,
          Nat.factorization_mul htrans_pos.ne' hsh_nz, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hnot_trans, zero_add] at hfac_eq
        have hd_double := hlarge_n p hpP hple hpdvd
        have h2le : 2 * (n.descFactorial (k + 1)).factorization p ≤
            ((n - (k + 1)).centralBinom).factorization p :=
          (hpP.pow_dvd_iff_le_factorization hsh_nz).mp hd_double
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd]
        exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hpP]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R19
