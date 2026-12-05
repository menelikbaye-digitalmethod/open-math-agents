import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
# The exponent of 2 as the 2-adic budget of the odd components (seven or more prime factors)

Reduces `Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H3` (given the product formula for unitary
perfect numbers and the valuation facts for `1 + p ^ e`, a uniform bound on `v₂(n)` for unitary
perfect `n` with at least seven distinct prime factors) to:

1. `H1` (2-adic balance): for every `n > 0` with `∏ (1 + p ^ e) = 2 n` over the prime powers
   `p ^ e` exactly dividing `n`, `v₂(n) + 1 = ∑ v₂(1 + p ^ e)` over the odd ones. This is the
   2-adic valuation of the product formula; the factor `1 + 2 ^ e` is odd.
2. `H2` (the core in the new parameter): the 2-adic budget `∑ v₂(1 + p ^ e)` over the odd prime
   powers exactly dividing a unitary perfect number with at least seven distinct prime factors
   is uniformly bounded.

`main` uses the product-formula premise of the step to apply `H1`, and turns the bound `B` on
the budget into the bound `B` on `v₂(n)`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R3

open Finset
open scoped BigOperators

/-- The 2-adic balance of the product formula `∏ (1 + p ^ e) = 2 n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2

/-- The 2-adic budget of the odd components is uniformly bounded (at least seven prime factors). -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1.H3 := by
  intro h1 h2 hprod _
  obtain ⟨B, hB⟩ := h2
  refine ⟨B, fun n hn h7 => ?_⟩
  obtain ⟨hpos, _, hf⟩ := hprod n hn
  have e1 := h1 n hpos hf
  have e2 := hB n hn h7
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R3
