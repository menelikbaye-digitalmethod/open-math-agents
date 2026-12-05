import OMAStatements.S_arxiv_1906_05798
import Mathlib
/-!
# Reduction arxiv-1906.05798.R1: split by the number of distinct prime factors
* `H1`: odd `n` with at most one distinct prime factor (`1` and odd prime powers): then
  `α₁ = α₂ = 1` would force `σ(n) = n`, impossible since `σ(n) ≥ n + 1` for `n > 1`;
* `H2`: odd `n` with at least two distinct prime factors (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_arxiv_1906_05798_R1
open OMA.S_arxiv_1906_05798 ArithmeticFunction

/-- Odd `n` with `ω(n) ≤ 1`. -/
def H1 : Prop := ∀ n : ℕ, Odd n → cardDistinctFactors n ≤ 1 → ¬ IsStrongAlpha n

/-- Odd `n` with `ω(n) ≥ 2` (the open core). -/
def H2 : Prop := ∀ n : ℕ, Odd n → 2 ≤ cardDistinctFactors n → ¬ IsStrongAlpha n

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1906_05798.main := by
  intro h1 h2 n hn
  by_cases h : cardDistinctFactors n ≤ 1
  · exact h1 n hn h
  · exact h2 n hn (by omega)

end OMA.R_arxiv_1906_05798_R1
