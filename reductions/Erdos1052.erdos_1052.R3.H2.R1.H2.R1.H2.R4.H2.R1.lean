import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4
import Mathlib

/-!
# The exponent of 2 as the 2-adic budget of the odd components (Fermat-factor branch)

Reduces `Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R4.H2` (a uniform bound on `v₂(n)` for unitary
perfect `n` with at least five distinct prime factors, `v₂(n) ≥ 1`, `1 + 2 ^ v₂(n)` dividing the
odd part, and `2 ^ (v₂(n) + 1)` dividing the odd-component product) to:

1. `H1` (Subbarao-Warren 2-adic balance): for every unitary perfect `n`,
   `v₂(n) + 1 = ∑ v₂(1 + p ^ e)` over the odd prime powers `p ^ e` exactly dividing `n`.
   It is the 2-adic valuation of the product formula `∏ (1 + p ^ e) = 2 n`; the factor
   `1 + 2 ^ e` is odd.
2. `H2` (the core in the new parameter): under the same hypotheses as the step, the 2-adic
   budget `∑ v₂(1 + p ^ e)` over the odd prime powers exactly dividing `n` is uniformly bounded.

`main` turns the bound `B` on the budget into the bound `B` on `v₂(n)`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4_H2_R1

open Finset
open scoped BigOperators

/-- The 2-adic balance of a unitary perfect number. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2

/-- The 2-adic budget of the odd components is uniformly bounded in the Fermat-factor branch. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ n.primeFactors.card →
    1 ≤ padicValNat 2 n →
    (1 + 2 ^ padicValNat 2 n) ∣ ordCompl[2] n →
    2 ^ (padicValNat 2 n + 1) ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4.H2 := by
  intro h1 h2
  obtain ⟨B, hB⟩ := h2
  refine ⟨B, fun n hn h5 h1v hd hd2 => ?_⟩
  have e1 := h1 n hn
  have e2 := hB n hn h5 h1v hd hd2
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4_H2_R1
