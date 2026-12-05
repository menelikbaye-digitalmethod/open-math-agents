import OMAReductions.R_Erdos1052_erdos_1052_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H1.R5 of step Erdos1052.erdos_1052.R2.H1

/-!
# Modulo-4 Residue Factorization, 2-Adic Conservation, and Harmonic Ceiling for the Repeated Odd Core

Reduces `OMA.R_Erdos1052_erdos_1052_R2.H1` (uniform upper bound on the repeated odd powerful part
`c(n) = ∏_{p ∈ R(n)} p ^ n.factorization p` of every unitary perfect number with at least four
simple odd prime factors) via the exact modulo-4 residue-class decomposition of `R(n)`, completely
distinct from external-contribution separation (`R1`), radical-vs-exponent (`R2`), greedy prefix
branching (`R3`), and even-vs-odd exponent parity (`R4`):

1. **Unconditional modulo-4 residue factorization (`repeated_odd_mod4_factorization`)**:
   Splitting `R(n) = {p ∈ n.primeFactors | p ≠ 2 ∧ n.factorization p ≠ 1}` into
   `R₁(n) = {p ∈ R(n) | p % 4 = 1}` and `R₃(n) = {p ∈ R(n) | p % 4 = 3}` gives the exact product
   factorization `c(n) = c₁(n) * c₃(n)`.
2. **Unconditional `1 mod 4` unitary-factor congruence (`mod4_one_unitary_factor_mod4`)**:
   Every prime `p ≡ 1 (mod 4)` satisfies `(1 + p ^ e) % 4 = 2` for every exponent `e : ℕ`, so its
   unitary factor `1 + p ^ e` contributes exact 2-adic valuation `1` regardless of the parity of `e`.
3. **`H1` (2-adic conservation and rational Bernoulli harmonic ceiling)**:
   For every unitary perfect `n` with `4 ≤ |S₁(n)|`:
   - `3 ≤ n.factorization 2` and `|S₁(n)| + |R₁(n)| + |R₃(n)| ≤ n.factorization 2 + 1`,
   - `∏_{p ∈ R(n)} (1 + 1 / p ^ v_p(n)) < 2` and `∑_{p ∈ R(n)} (1 / p ^ v_p(n)) < 1`,
   - `∀ p ∈ R₁(n), (1 + p ^ n.factorization p) % 4 = 2`.
4. **`H2` (Uniform `1 mod 4` and `3 mod 4` repeated odd core bounds)**:
   Uniform bounds `c₁(n) ≤ B₁` and `c₃(n) ≤ B₃` for every unitary perfect `n` with `4 ≤ |S₁(n)|`
   satisfying the `H1` constraints.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5

open Finset
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod prod_primeFactors_pow_self)

/-- Unitary balance equation `∏_{p ∈ n.primeFactors} (1 + p ^ v_p(n)) = 2 * n`. -/
theorem balance_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [← sum_udiv_eq_prod hpos.ne', hsum]

/-- Every prime `p ≡ 1 (mod 4)` satisfies `(1 + p ^ e) % 4 = 2` for all `e : ℕ`. -/
theorem mod4_one_unitary_factor_mod4 {p : ℕ} (hp : p % 4 = 1) (e : ℕ) :
    (1 + p ^ e) % 4 = 2 := by
  have hpow : p ^ e % 4 = 1 := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ, Nat.mul_mod, ih, hp]
  rw [Nat.add_mod, hpow]

/-- Exact modulo-4 factorization of the repeated odd powerful part `c(n) = c₁(n) * c₃(n)`. -/
theorem repeated_odd_mod4_factorization (n : ℕ) :
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p ^ n.factorization p) =
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1),
      p ^ n.factorization p) *
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3),
      p ^ n.factorization p) := by
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have hsplit := (Finset.prod_filter_mul_prod_filter_not R (fun p => p % 4 = 1)
    (fun p => p ^ n.factorization p)).symm
  have hR1 : R.filter (fun p => p % 4 = 1) =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1) := by
    ext p; simp only [R, Finset.mem_filter]; tauto
  have hR3 : R.filter (fun p => ¬ p % 4 = 1) =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3) := by
    ext p
    simp only [R, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, hpne2, hfac⟩, hnot1⟩
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hodd : p % 2 = 1 := by
        rcases hprime.eq_two_or_odd with rfl | h
        · exact absurd rfl hpne2
        · exact h
      exact ⟨hp, hpne2, hfac, by omega⟩
    · rintro ⟨hp, hpne2, hfac, hp3⟩
      exact ⟨⟨hp, hpne2, hfac⟩, by omega⟩
  rw [hR1, hR3] at hsplit
  exact hsplit

/-- 2-adic valuation conservation (`3 ≤ v_2(n)`, `|S₁| + |R₁| + |R₃| ≤ v_2(n) + 1`), rational
Bernoulli harmonic ceiling (`∏_R (1 + 1/p^e) < 2`, `∑_R 1/p^e < 1`), and `1 mod 4` congruence
law for every unitary perfect number with at least four simple odd prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    3 ≤ n.factorization 2 ∧
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)).card ≤
      n.factorization 2 + 1 ∧
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (1 + (1 : ℚ) / (p ^ n.factorization p : ℚ))) < 2 ∧
    (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (1 : ℚ) / (p ^ n.factorization p : ℚ)) < 1 ∧
    (∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1),
      (1 + p ^ n.factorization p) % 4 = 2)

/-- Uniform upper bounds on the `1 mod 4` and `3 mod 4` repeated odd cores under the `H1`
2-adic conservation, harmonic ceiling, and modulo-4 congruence constraints. -/
def H2 : Prop :=
  ∃ B₁ B₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    3 ≤ n.factorization 2 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)).card ≤
      n.factorization 2 + 1 →
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (1 + (1 : ℚ) / (p ^ n.factorization p : ℚ))) < 2 →
    (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (1 : ℚ) / (p ^ n.factorization p : ℚ)) < 1 →
    (∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1),
      (1 + p ^ n.factorization p) % 4 = 2) →
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1),
      p ^ n.factorization p) ≤ B₁ ∧
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3),
      p ^ n.factorization p) ≤ B₃

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2.H1 := by
  rintro h1 ⟨B₁, B₃, h2⟩
  refine ⟨B₁ * B₃, fun n hn h4 => ?_⟩
  obtain ⟨h3, h2ad, hprod, hsum, hmod4⟩ := h1 n hn h4
  obtain ⟨hc1, hc3⟩ := h2 n hn h4 h3 h2ad hprod hsum hmod4
  rw [repeated_odd_mod4_factorization n]
  exact Nat.mul_le_mul hc1 hc3

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5
