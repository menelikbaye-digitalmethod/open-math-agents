import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2
import Mathlib

/-!
# The 2-adic balance as an extra premise

Reduces `Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R2.H2` (for unitary perfect `n` with at least four distinct prime factors,
every odd prime exponent is at most `E`, uniformly) to:

1. `H1` (Subbarao-Warren 2-adic balance): for every unitary perfect `n`,
   `v₂(n) + 1 = ∑ v₂(1 + p ^ e)` over the odd prime powers `p ^ e` exactly dividing `n`.
   It is the 2-adic valuation of the product formula `∏ (1 + p ^ e) = 2 n`; the factor
   `1 + 2 ^ e` is odd.
2. `H2`: the step itself with this 2-adic balance available as an additional premise.

`main` proves the premise from `H1` and applies `H2`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H2_R2

open Finset Nat

/-- The 2-adic balance of a unitary perfect number. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2

/-- The step with the 2-adic balance as an additional premise. -/
def H2 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2.H2 := by
  intro h1 h2
  obtain ⟨E, hB⟩ := h2
  exact ⟨E, fun n hn h4 => hB n hn h4 (h1 n hn)⟩

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H2_R2
