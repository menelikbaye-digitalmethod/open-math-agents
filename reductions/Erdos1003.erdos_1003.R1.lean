import FormalConjectures.ErdosProblems.«1003»

-- Reduction Erdos1003.erdos_1003.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos1003_erdos_1003_R1

open scoped Nat

def H1 : Prop :=
  (
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
    n * (∏ p ∈ n.primeFactors, (p - 1)) * (∏ q ∈ (n + 1).primeFactors, q) =
    (n + 1) * (∏ q ∈ (n + 1).primeFactors, (q - 1)) * (∏ p ∈ n.primeFactors, p)
  ) →
  Set.Infinite {n | φ n = φ (n + 1)}

def H2 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
    n * (∏ p ∈ n.primeFactors, (p - 1)) * (∏ q ∈ (n + 1).primeFactors, q) =
    (n + 1) * (∏ q ∈ (n + 1).primeFactors, (q - 1)) * (∏ p ∈ n.primeFactors, p)

theorem main : H1 → H2 → type_of% @Erdos1003.erdos_1003 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1003_erdos_1003_R1
