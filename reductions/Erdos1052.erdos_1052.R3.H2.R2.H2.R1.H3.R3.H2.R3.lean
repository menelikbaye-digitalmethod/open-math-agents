import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3
import Mathlib

/-!
# The exponent of 2 as the 2-adic budget of the odd components

Reduces `Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R3.H2` (a uniform bound on `v₂(n)` for unitary
perfect numbers `n` whose odd part is not squarefree) to:

1. `H1` (Subbarao-Warren 2-adic balance): for every unitary perfect `n`,
   `v₂(n) + 1 = ∑ v₂(1 + p ^ e)` over the odd prime powers `p ^ e` exactly dividing `n`.
   This follows from `∏ (1 + p ^ e) = 2 n` over all prime powers exactly dividing `n` by taking
   2-adic valuations; the factor `1 + 2 ^ e` is odd.
2. `H2` (the core in the new parameter): the 2-adic budget `∑ v₂(1 + p ^ e)` over the odd prime
   powers exactly dividing a unitary perfect number with non-squarefree odd part is uniformly
   bounded.

`main` turns the bound `B` on the budget into the bound `B` on `v₂(n)`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R3

/-- The 2-adic balance of a unitary perfect number. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2

/-- The 2-adic budget of the odd components is uniformly bounded (non-squarefree odd part). -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ n.factorization 2) →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3.H2 := by
  intro h1 h2
  obtain ⟨B, hB⟩ := h2
  refine ⟨B, fun n hn hsq => ?_⟩
  have e1 := h1 n hn
  have e2 := hB n hn hsq
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R3
