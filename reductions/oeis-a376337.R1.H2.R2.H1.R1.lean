import OMAReductions.R_oeis_a376337_R1_H2_R2

/-!
# Reduction oeis-a376337.R1.H2.R2.H1.R1: even vs odd composite candidates

The parent classifies the squarefree-offset solutions of the totient identity
as the single value `candidate = 9`. That family splits into even candidates
(H1) and odd candidates (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a376337_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ candidate : ℕ, Even candidate → 1 ≤ candidate → ¬ candidate.Prime →
    Squarefree (candidate + 1) →
    candidate.totient + 2 = 2 * ∏ factor ∈ (candidate + 1).primeFactors, (factor - 1) →
    candidate = 9

def H2 : Prop :=
  ∀ candidate : ℕ, Odd candidate → 1 ≤ candidate → ¬ candidate.Prime →
    Squarefree (candidate + 1) →
    candidate.totient + 2 = 2 * ∏ factor ∈ (candidate + 1).primeFactors, (factor - 1) →
    candidate = 9

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1_H2_R2.H1 := by
  intro heven hodd candidate hc hnp hsf heq
  rcases Nat.even_or_odd candidate with h | h
  · exact heven candidate h hc hnp hsf heq
  · exact hodd candidate h hc hnp hsf heq

end OMA.R_oeis_a376337_R1_H2_R2_H1_R1
