import OMAReductions.R_Erdos1052_erdos_1052_R3
import Mathlib

/-!
# Multiplicative 2-Adic Valuation Decomposition for Unitary Perfect Numbers (`Erdos1052.R3.H2.R3`)

We reduce `OMA.R_Erdos1052_erdos_1052_R3.H2` (boundedness of `padicValNat 2 n` on unitary perfect
numbers) into three hypotheses:
1. `H1` (Multiplicative Euler-product identity): every unitary perfect number `n` is positive and
   satisfies `∏_{p ∈ n.primeFactors} (1 + p ^ n.factorization p) = 2 * n`.
2. `H2` (Exact unit 2-adic contribution of square-part and `1 (mod 4)` primes): for every odd
   prime `p` and exponent `e`, if `Even e` or `p % 4 = 1`, then `(1 + p ^ e).factorization 2 = 1`.
3. `H3` (Open arithmetic core): uniform bound on both the count of odd prime factors with
   `Even (n.factorization p) ∨ p % 4 = 1` and the `2`-adic valuation sum over odd prime factors
   with `p % 4 = 3 ∧ Odd (n.factorization p)`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3

open Finset
open scoped BigOperators

/-- Multiplicative Euler-product characterization of unitary perfect numbers. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

/-- Exact 2-adic valuation of `1 + p ^ e` for odd primes `p` when `Even e` or `p % 4 = 1`. -/
def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1

/-- Uniform bound on unit-contributing odd prime factors and higher-2-adic `3 (mod 4)` factors. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))).card ≤ B ∧
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)),
        (1 + p ^ n.factorization p).factorization 2 ≤ B

lemma two_factorization_one_add_two_pow {e : ℕ} (he : 1 ≤ e) :
    (1 + 2 ^ e).factorization 2 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hdvd
  have hpow : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
  have h1 : 2 ∣ (1 + 2 ^ e) - 2 ^ e := Nat.dvd_sub hdvd hpow
  simp at h1

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3.H2 := by
  intro h1 h2 h3
  obtain ⟨B, hB⟩ := h3
  refine ⟨2 * B, fun n hn => ?_⟩
  obtain ⟨hpos, hprod⟩ := h1 n hn
  obtain ⟨hcard1, hsum2⟩ := hB n hpos hprod
  have h2n_val : (2 * n).factorization 2 = 1 + padicValNat 2 n := by
    rw [Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_def n Nat.prime_two]
  have hlhs_val : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  have hdrop2 : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2),
        (1 + p ^ n.factorization p).factorization 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p => p ≠ 2)]
    suffices h0 : ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≠ 2),
        (1 + p ^ n.factorization p).factorization 2 = 0 by omega
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_filter] at hp
    have hp2 : p = 2 := by omega
    subst hp2
    have he1 : 1 ≤ n.factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp
        (Nat.dvd_of_mem_primeFactors hp.1)
    exact two_factorization_one_add_two_pow he1
  let P : ℕ → Prop := fun p => Even (n.factorization p) ∨ p % 4 = 1
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    (n.primeFactors.filter (fun p => p ≠ 2)) P
    (fun p => (1 + p ^ n.factorization p).factorization 2)).symm
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have hS1 : ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ P p),
      (1 + p ^ n.factorization p).factorization 2 =
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ P p)).card := by
    have h1_each : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ P p),
        (1 + p ^ n.factorization p).factorization 2 = 1 := by
      intro p hp
      rw [Finset.mem_filter] at hp
      exact h2 p (n.factorization p) (Nat.prime_of_mem_primeFactors hp.1) hp.2.1 hp.2.2
    rw [Finset.sum_congr rfl h1_each, Finset.sum_const, smul_eq_mul, mul_one]
  have heq_tot : 1 + padicValNat 2 n =
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2),
        (1 + p ^ n.factorization p).factorization 2 := by
    calc
      1 + padicValNat 2 n = (2 * n).factorization 2 := h2n_val.symm
      _ = (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 := by rw [hprod]
      _ = ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := hlhs_val
      _ = _ := hdrop2
  dsimp only [P] at hsplit hS1
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3
