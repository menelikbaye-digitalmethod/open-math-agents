import FormalConjectures.ErdosProblems.«9»

-- Reduction Erdos9.erdos_9.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos9_erdos_9_R1

open scoped Classical

def H1 : Prop :=
  (
  ∃ c : ℕ, 1 ≤ c ∧ ∀ N : ℕ, ∃ M : ℕ, N ≤ M ∧ 1 ≤ M ∧
    M ≤ c * ((Finset.range M).filter fun m =>
      ∀ k l : ℕ, k ≤ l → 2 ^ k + 2 ^ l < 2 * m + 1 →
        ¬ (2 * m + 1 - 2 ^ k - 2 ^ l).Prime).card
  ) →
  0 < Erdos9.Erdos9A.upperDensity

def H2 : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ N : ℕ, ∃ M : ℕ, N ≤ M ∧ 1 ≤ M ∧
    M ≤ c * ((Finset.range M).filter fun m =>
      ∀ k l : ℕ, k ≤ l → 2 ^ k + 2 ^ l < 2 * m + 1 →
        ¬ (2 * m + 1 - 2 ^ k - 2 ^ l).Prime).card

theorem main : H1 → H2 → type_of% @Erdos9.erdos_9 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos9_erdos_9_R1
