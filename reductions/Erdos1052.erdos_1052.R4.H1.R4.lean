import OMAReductions.R_Erdos1052_erdos_1052_R4
import Mathlib

-- Reduction Erdos1052.erdos_1052.R4.H1.R4 of step Erdos1052.erdos_1052.R4.H1

/-!
# Harmonic-Product, 3-Adic Residue, and Threshold-Tail Reduction for Simple Odd Unitary Primes

This reduction attacks `OMA.R_Erdos1052_erdos_1052_R4.H1` (a uniform bound on the simple odd prime
factors `S₁(n) = {p ∈ n.primeFactors | p ≠ 2 ∧ n.factorization p = 1}` of a unitary perfect number)
via the rational unitary Euler-product harmonic ceiling, 3-adic residue obstruction, and prime-cutoff
tail decomposition:

1. **Unconditional Subbarao-Wall `mod 4` weighted count**: For every unitary perfect number `n`,
   every `p ∈ S₁(n)` contributes an even factor `1 + p` to `2 * n`, and every `p ∈ S₁(n)` with
   `p % 4 = 3` contributes a multiple of `4`, yielding
   `|S₁(n)| + |{p ∈ S₁(n) | p % 4 = 3}| ≤ n.factorization 2 + 1`.
2. **Unconditional prime-threshold partition**: For any cutoff `M : ℕ`, splitting `S₁(n)` into
   primes `< M` and primes `≥ M` bounds the small part uniformly by `((Finset.range M).filter Nat.Prime).card`.
3. **`H1` (Rational Euler-product harmonic ceiling and 3-adic residue bound)**: For every unitary
   perfect number `n`, `∏_{p ∈ S₁(n)} (1 + 1 / p) < 2`, `∑_{p ∈ S₁(n)} (1 / p) < 1`, and
   `|{p ∈ S₁(n) | p % 3 = 2}| ≤ n.factorization 3`.
4. **`H2` (Uniform threshold-tail bound)**: There exist `M, B : ℕ` such that every unitary perfect
   number satisfying the three `H1` structural constraints has at most `B` simple odd prime factors
   `p ≥ M`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4

open Finset
open OMA.R_Erdos1052_erdos_1052_R4 (balance_eq)

/-- Unconditional Subbarao-Wall weighted 2-adic bound on simple odd prime factors:
every `p ∈ S₁(n)` contributes a factor `2` to `1 + p`, and every `p ∈ S₁(n)` with `p % 4 = 3`
contributes an additional factor `2` (since `4 ∣ 1 + p`). -/
theorem simple_odd_mod4_two_adic_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 4 = 3)).card ≤
      n.factorization 2 + 1 := by
  have hbal := balance_eq hn
  have hnpos : 0 < n := hn.2
  have h2n_ne : 2 * n ≠ 0 := by omega
  let S1 := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let S13 := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 4 = 3)
  have hS1_sub : S1 ⊆ n.primeFactors := Finset.filter_subset _ _
  have hprod_dvd : (∏ p ∈ S1, (1 + p ^ n.factorization p)) ∣ 2 * n := by
    rw [← hbal]
    exact Finset.prod_dvd_prod_of_subset S1 n.primeFactors (fun p => 1 + p ^ n.factorization p) hS1_sub
  have h2_each : ∀ p ∈ S1, (if p % 4 = 3 then 4 else 2) ∣ (1 + p ^ n.factorization p) := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hmem.1
    have hpne2 : p ≠ 2 := hmem.2.1
    have hfac1 : n.factorization p = 1 := hmem.2.2
    rw [hfac1, pow_one]
    have hodd : p % 2 = 1 := by
      rcases hprime.eq_two_or_odd with rfl | h
      · exact absurd rfl hpne2
      · exact h
    split_ifs with h4
    · omega
    · omega
  have hpow_dvd_prod : (∏ p ∈ S1, if p % 4 = 3 then 4 else 2) ∣
      ∏ p ∈ S1, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_dvd _ _ h2_each
  have hpow_eq : (∏ p ∈ S1, if p % 4 = 3 then 4 else 2) = 2 ^ (S1.card + S13.card) := by
    have hsplit : S13 = S1.filter (fun p => p % 4 = 3) := by
      ext p
      simp only [S13, S1, Finset.mem_filter]
      tauto
    have hrewrite :
        (∏ p ∈ S1, if p % 4 = 3 then 4 else 2) =
          (∏ p ∈ S1, 2) * (∏ p ∈ S1, if p % 4 = 3 then 2 else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      split_ifs <;> norm_num
    rw [hrewrite, Finset.prod_const, ← Finset.prod_filter, ← hsplit, Finset.prod_const, ← pow_add]
  have h2pow_dvd : 2 ^ (S1.card + S13.card) ∣ 2 * n := by
    rw [← hpow_eq]
    exact hpow_dvd_prod.trans hprod_dvd
  have hfac_le := (Nat.factorization_le_iff_dvd (by positivity) h2n_ne).mpr h2pow_dvd 2
  rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two] at hfac_le
  change S1.card + S13.card ≤ n.factorization 2 + 1
  omega

/-- Unconditional threshold partition of the simple odd prime factors of `n` at cutoff `M`. -/
theorem simple_odd_threshold_split (n M : ℕ) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤
      ((Finset.range M).filter Nat.Prime).card +
        (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ M ≤ p)).card := by
  let S1 := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  have hsplit := Finset.card_filter_add_card_filter_not (s := S1) (p := fun p => p < M)
  have hsmall : (S1.filter (fun p => p < M)).card ≤ ((Finset.range M).filter Nat.Prime).card := by
    refine Finset.card_le_card fun p hp => ?_
    have h1 := Finset.mem_filter.mp hp
    have h2 := Finset.mem_filter.mp h1.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1.2, Nat.prime_of_mem_primeFactors h2.1⟩
  have hlarge : S1.filter (fun p => ¬ p < M) =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ M ≤ p) := by
    ext p
    simp only [S1, Finset.mem_filter, not_lt]
    tauto
  rw [hlarge] at hsplit
  change S1.card ≤ _
  omega

/-- Rational unitary Euler-product harmonic ceiling (`∏ (1 + 1/p) < 2`, `∑ 1/p < 1`) and 3-adic
residue-class ceiling (`|{p ∈ S₁(n) | p % 3 = 2}| ≤ v_3(n)`) for simple odd prime factors of every
unitary perfect number. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 + (1 : ℚ) / (p : ℚ))) < 2 ∧
    (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 : ℚ) / (p : ℚ)) < 1 ∧
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3

/-- Uniform bound on the number of large simple odd prime factors `p ≥ M` of any unitary perfect
number obeying the `H1` harmonic-product and 3-adic residue constraints. -/
def H2 : Prop :=
  ∃ (M B : ℕ), ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ M ≤ p)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4.H1 := by
  rintro h1 ⟨M, B, h2⟩
  refine ⟨((Finset.range M).filter Nat.Prime).card + B, fun n hn => ?_⟩
  obtain ⟨hprod, hsum, h3⟩ := h1 n hn
  have htail := h2 n hn hprod hsum h3
  have hsplit := simple_odd_threshold_split n M
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4
