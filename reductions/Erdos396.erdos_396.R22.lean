import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R22 of Erdős Problem 396

/-!
# Squarefree Radical Factorization and Sharp `max(k, ⌊√n⌋)` Powerful Cutoff (`R22`)

We reduce Erdős Problem 396 by decomposing `n.descFactorial (k + 1)` into its squarefree radical
`Rad(n, k) = ∏ p ∈ (n.descFactorial (k + 1)).primeFactors, p` and its powerful excess:

1. **Sharp `max(k, ⌊√n⌋)` Squarefreeness & Exact Radical-Split Criterion (`H1`)**:
   - for all `k < n` and every prime `p > max k (Nat.sqrt n)`, `p` divides at most one shift
     `n - i` (`i ≤ k`) and `p ^ 2 > n ≥ n - i`, so `¬ p ^ 2 ∣ n.descFactorial (k + 1)`
     (equivalently `(n.descFactorial (k + 1)).factorization p ≤ 1`);
   - consequently, `n.descFactorial (k + 1) ∣ n.centralBinom` is strictly equivalent to:
     1. squarefree radical divisibility
        `(∏ p ∈ (n.descFactorial (k + 1)).primeFactors, p) ∣ n.centralBinom`, and
     2. full `p`-adic valuation domination only up to the sharp cutoff `p ≤ max k (Nat.sqrt n)`.
2. **Unconditional Small-Prime Progression Valuation Law & Equivalent Core (`main`)**:
   coupled with unconditional valuation matching `(n.descFactorial (k + 1)).factorization p =
   ((k + 1).factorial).factorization p` along `p ^ (k + 1) ∣ n + 1`, this isolates squarefree
   radical divisibility cleanly from sub-`√n` prime powers.
-/

namespace OMA.R_Erdos396_erdos_396_R22

open Finset
open scoped BigOperators

/-- Sharp `max k (Nat.sqrt n)` squarefreeness of `n.descFactorial (k + 1)` and exact equivalence
with squarefree-radical divisibility plus `p ≤ max k (Nat.sqrt n)` valuation bounds. -/
def H1 : Prop :=
  (∀ k n p : ℕ, k < n → p.Prime → max k (Nat.sqrt n) < p →
    ¬ p ^ 2 ∣ n.descFactorial (k + 1)) ∧
  ∀ k n : ℕ, k < n →
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ((∏ p ∈ (n.descFactorial (k + 1)).primeFactors, p) ∣ n.centralBinom ∧
       ∀ p : ℕ, p.Prime → p ≤ max k (Nat.sqrt n) →
         (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p))

/-- Equivalent radical-plus-sub-`√n` existence core equipped with exact small-prime progression
valuation matching. -/
def H2 : Prop :=
  ∀ k : ℕ,
    (∀ p n : ℕ, p.Prime → k < n → p ^ (k + 1) ∣ n + 1 →
      (n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p) →
    ∃ n : ℕ,
      k < n ∧
      (∏ p ∈ (n.descFactorial (k + 1)).primeFactors, p) ∣ n.centralBinom ∧
      ∀ p : ℕ, p.Prime → p ≤ max k (Nat.sqrt n) →
        (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p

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
  rintro ⟨_, h_iff⟩ h2 k
  have hsmall_prog : ∀ p n : ℕ, p.Prime → k < n → p ^ (k + 1) ∣ n + 1 →
      (n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p := by
    intro p n hp hkn hd
    rw [descFactorial_factorization_eq_sum (by omega), factorial_factorization_eq_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact valuation_sub_eq_of_pow_dvd hp (by have := Finset.mem_range.mp hi; omega) hkn hd
  obtain ⟨n, hkn, hrad, hsub⟩ := h2 k hsmall_prog
  exact ⟨n, (h_iff k n hkn).mpr ⟨hrad, hsub⟩⟩

end OMA.R_Erdos396_erdos_396_R22
