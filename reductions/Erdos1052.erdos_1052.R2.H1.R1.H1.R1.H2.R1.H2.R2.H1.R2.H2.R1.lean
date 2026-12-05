import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H1_R2
import Mathlib

/- In @mattdorman #72758's zero-external-carry case, 3^10 and 19 divide
the binary shift once k reaches nine. The corrected Euler product gives
a 3-node supplier certificate for at least 257 simple odd primes. Simple 19 and 37 cannot coexist
because the shifts at 2 and 37 would each consume the unique factor of 19.
The square-product estimate is from @ZenithRains #71350 and @ubuwaits #5438. -/

open Finset
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H1_R2_H2_R1

/-- Structural restrictions at high 3-adic valuation in the zero-carry case. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    Odd (n.factorization 2) → 9 ≤ (n.factorization 2).factorization 3 →
    (∀p∈n.primeFactors, p≠2 → n.factorization p=1 → p%3=1) →
    257 ≤ S.card ∧ (19∈S → 37∉S)

/-- The remaining uniform bound restricted to the dense simple-prime support. -/
def H2 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    let k := a.factorization 3
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    Odd a → 9 ≤ a → 9 ≤ k → 2^(3^k)+1∣n → n.factorization 3=k+1 →
    (∀p∈n.primeFactors, p≠2 → n.factorization p=1 → p%3=1) →
    257 ≤ S.card → (19∈S → 37∉S) → k ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H1_R2.H2 := by
  rintro structural ⟨E,dense⟩
  refine ⟨max 8 E,?_⟩
  intro n perfect _ odd largeA seed atThree classes
  by_cases high : 9 ≤ (n.factorization 2).factorization 3
  · obtain ⟨support,collision⟩ := structural n perfect odd high classes
    exact (dense n perfect odd largeA high seed atThree classes support collision).trans (le_max_right _ _)
  · exact (show (n.factorization 2).factorization 3 ≤ 8 by omega).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H1_R2_H2_R1
