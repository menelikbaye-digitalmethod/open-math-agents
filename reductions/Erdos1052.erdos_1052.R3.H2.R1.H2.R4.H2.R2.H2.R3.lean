import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2
import Mathlib

/-!
# Odd-prime exponent transfer sum and 2-adic cofactor constraints for unitary perfect numbers

`OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2.H2` asks for a uniform upper bound `E` on
`n.factorization p` over all unitary perfect numbers `n` with at least four distinct prime factors
and all odd primes `p ∈ n.primeFactors`.

This reduction splits out two provable structural invariants from the unitary product equation
`∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n`:
- `H1`: Because `p` is odd (`p ≠ 2`) and `1 + p ^ n.factorization p` is coprime to `p`, taking
  `padicValNat p` of both sides expresses `n.factorization p` explicitly as the transfer sum
  `∑ q ∈ n.primeFactors.erase p, padicValNat p (1 + q ^ n.factorization q)`.
- `H2`: Any unitary perfect number `n` with `4 ≤ n.primeFactors.card` satisfies `2 ≤ padicValNat 2 n`,
  `(1 + p ^ n.factorization p) ∣ 2 * n`, and the 2-adic valuation bound
  `padicValNat 2 (1 + p ^ n.factorization p) + (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 2`.
- `H3`: The remaining bounded-exponent problem under these exact transfer-sum and 2-adic constraints.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H2_R3

open Finset
open scoped BigOperators

/-- Exact odd-prime exponent transfer formula: `n.factorization p` equals the sum of
`padicValNat p (1 + q ^ n.factorization q)` over all other prime factors `q` of `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors, p ≠ 2 →
      n.factorization p = ∑ q ∈ n.primeFactors.erase p, padicValNat p (1 + q ^ n.factorization q)

/-- 2-adic and cofactor divisibility bounds for odd prime factors of unitary perfect numbers with
at least four distinct prime factors. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors, p ≠ 2 →
      2 ≤ padicValNat 2 n ∧
      (1 + p ^ n.factorization p) ∣ 2 * n ∧
      padicValNat 2 (1 + p ^ n.factorization p) + (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 2

/-- Bounded odd-prime exponent for unitary perfect numbers with at least four prime factors
carrying the exact transfer-sum and 2-adic cofactor constraints. -/
def H3 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors, p ≠ 2 →
      n.factorization p = ∑ q ∈ n.primeFactors.erase p, padicValNat p (1 + q ^ n.factorization q) →
      2 ≤ padicValNat 2 n →
      (1 + p ^ n.factorization p) ∣ 2 * n →
      padicValNat 2 (1 + p ^ n.factorization p) + (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 2 →
      n.factorization p ≤ E

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2.H2 := by
  intro h1 h2 h3
  obtain ⟨E, hE⟩ := h3
  refine ⟨E, fun n hn hc p hp hp2 => ?_⟩
  have hsum := h1 n hn hc p hp hp2
  obtain ⟨ha2, hdvd, hval⟩ := h2 n hn hc p hp hp2
  exact hE n hn hc p hp hp2 hsum ha2 hdvd hval

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H2_R3
