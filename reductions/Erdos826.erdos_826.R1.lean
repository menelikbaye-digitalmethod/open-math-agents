import FormalConjectures.ErdosProblems.«826»

-- Reduction Erdos826.erdos_826.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos826_erdos_826_R1

open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  (
  ∃ C : ℕ, 1 ≤ C ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ k : ℕ, 1 ≤ k →
    (∏ p ∈ (n + k).primeFactors, ((n + k).factorization p + 1)) ≤ C * k
  ) →
  ∃ C > (0 : ℝ), { n | ∀ k ≥ 1, σ 0 (n + k) ≤ C * k }.Infinite

def H2 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ k : ℕ, 1 ≤ k →
    (∏ p ∈ (n + k).primeFactors, ((n + k).factorization p + 1)) ≤ C * k

theorem main : H1 → H2 → type_of% @Erdos826.erdos_826 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos826_erdos_826_R1
