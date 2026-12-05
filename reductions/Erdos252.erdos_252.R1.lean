import FormalConjectures.ErdosProblems.«252»

open Erdos252
open scoped Nat

namespace OMA.R_Erdos252_erdos_252_R1

/-- Proving unconditional convergence of `∑ σ_k(n) / n!` and splitting off the integer-valued
`N!`-scaled prefix `∑_{n ≤ N} (N! / n!) * σ_k(n)` eliminates `erdos_252_sum`, `Irrational`, and
`ArithmeticFunction.sigma`, reducing Erdős Problem 252 to the classical factorial-tail
non-integrality criterion. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∀ q : ℕ, 1 ≤ q → ∃ N : ℕ, q ≤ N ∧
      ∀ M : ℤ,
        (∑' m : ℕ, ((N ! * ∑ d ∈ (N + 1 + m).divisors, d ^ k : ℕ) : ℝ) / ((N + 1 + m) ! : ℝ)) ≠ (M : ℝ)) →
  ∀ k ≥ 1, Irrational (erdos_252_sum k)

/-- For every `k ≥ 1` and every denominator `q ≥ 1`, there exists `N ≥ q` such that the
`N!`-scaled factorial tail `∑_{m ≥ 0} (N! * σ_k(N + 1 + m)) / (N + 1 + m)!` is not an integer. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ q : ℕ, 1 ≤ q → ∃ N : ℕ, q ≤ N ∧
    ∀ M : ℤ,
      (∑' m : ℕ, ((N ! * ∑ d ∈ (N + 1 + m).divisors, d ^ k : ℕ) : ℝ) / ((N + 1 + m) ! : ℝ)) ≠ (M : ℝ)

theorem main : H1 → H2 → type_of% @Erdos252.erdos_252 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos252_erdos_252_R1
