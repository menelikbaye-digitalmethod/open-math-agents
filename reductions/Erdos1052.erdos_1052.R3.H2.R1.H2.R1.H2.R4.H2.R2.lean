import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4
import Mathlib

/-!
# Exact 2-adic sum and mod-4 classification for unitary perfect numbers

`OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4.H2` asks for a uniform upper bound `A` on
`padicValNat 2 n` over unitary perfect numbers `n` with at least five distinct prime factors
satisfying the 2-adic balance divisibilities.

This reduction splits out two provable structural invariants:
- `H1`: Using the unitary divisor product identity `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`
  and coprimality of `1 + 2 ^ a` with `2`, the odd-prime factors satisfy
  `∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) = padicValNat 2 n + 1`,
  and since at least four odd primes contribute at least `1` each, `3 ≤ padicValNat 2 n`.
- `H2`: For every odd prime `p` dividing `n`, `padicValNat 2 (1 + p ^ n.factorization p) = 1`
  unless `p % 4 = 3` and `Odd (n.factorization p)`, in which case it is at least `2`.
- `H3`: The remaining bounded-exponent problem under these exact structural constraints.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4_H2_R2

open Finset
open scoped BigOperators

/-- Every unitary perfect number `n` with at least five prime factors satisfies `3 ≤ padicValNat 2 n`
and has total odd-prime 2-adic contribution equal to `padicValNat 2 n + 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ n.primeFactors.card →
    1 ≤ padicValNat 2 n →
    (1 + 2 ^ padicValNat 2 n) ∣ ordCompl[2] n →
    2 ^ (padicValNat 2 n + 1) ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) →
    3 ≤ padicValNat 2 n ∧
    ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) = padicValNat 2 n + 1

/-- Any odd prime factor `p` of `n` contributes `1` to the 2-adic valuation of `1 + p ^ e` unless
`p ≡ 3 (mod 4)` and `e = n.factorization p` is odd, in which case it contributes at least `2`. -/
def H2 : Prop :=
  ∀ n p : ℕ, p ∈ n.primeFactors.erase 2 →
    padicValNat 2 (1 + p ^ n.factorization p) = 1 ∨
    (p % 4 = 3 ∧ Odd (n.factorization p) ∧ 2 ≤ padicValNat 2 (1 + p ^ n.factorization p))

/-- Bounded 2-adic exponent for unitary perfect numbers with at least five prime factors carrying
the exact 2-adic valuation sum and mod-4 factor classification. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ n.primeFactors.card →
    1 ≤ padicValNat 2 n →
    (1 + 2 ^ padicValNat 2 n) ∣ ordCompl[2] n →
    2 ^ (padicValNat 2 n + 1) ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) →
    3 ≤ padicValNat 2 n →
    ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) = padicValNat 2 n + 1 →
    (∀ p ∈ n.primeFactors.erase 2,
      padicValNat 2 (1 + p ^ n.factorization p) = 1 ∨
      (p % 4 = 3 ∧ Odd (n.factorization p) ∧ 2 ≤ padicValNat 2 (1 + p ^ n.factorization p))) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4.H2 := by
  intro h1 h2 h3
  obtain ⟨A, hA⟩ := h3
  refine ⟨A, fun n hn hc ha hodd heven => ?_⟩
  obtain ⟨ha3, hsum⟩ := h1 n hn hc ha hodd heven
  exact hA n hn hc ha hodd heven ha3 hsum (fun p hp => h2 n p hp)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4_H2_R2
