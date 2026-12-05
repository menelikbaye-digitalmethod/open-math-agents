import FormalConjectures.ErdosProblems.«510»
import Mathlib.RingTheory.Polynomial.Chebyshev

open Real Filter
open scoped Finset

namespace OMA.R_Erdos510_erdos_510_R1

/-- Expressing `Real.cos (n * θ)` via Chebyshev polynomials `Polynomial.Chebyshev.T ℚ n` at
`x = Real.cos θ` and evaluating at `θ = Real.arccos q` for rational `q ∈ [-1, 1]` eliminates
`Real.cos`, `Real.sqrt`, `ℝ`, and `Filter.atTop`, reducing Chowla's cosine problem (Erdős 510)
to rational negative minima of sums of Chebyshev polynomials on `[-1, 1] ∩ ℚ`. -/
def H1 : Prop :=
  (∃ k N₀ : ℕ, 1 ≤ k ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ A : Finset ℕ, 0 ∉ A → A.card = N →
        ∃ q : ℚ, -1 ≤ q ∧ q ≤ 1 ∧
          (∑ n ∈ A, (Polynomial.Chebyshev.T ℚ (n : ℤ)).eval q) < 0 ∧
          (N : ℚ) < (k : ℚ) ^ 2 * (∑ n ∈ A, (Polynomial.Chebyshev.T ℚ (n : ℤ)).eval q) ^ 2) →
  ∃ (c : ℝ) (hc : 0 < c),
    ∀ᶠ N in atTop, ∀ (A : Finset ℕ), 0 ∉ A → #A = N →
      ∃ θ, ∑ n ∈ A, cos (n * θ) < -c * sqrt N

/-- There exist `k ≥ 1` and `N₀` such that for every `N ≥ N₀` and every `N`-element set `A` of
positive integers, there is a rational `q ∈ [-1, 1]` where `S = ∑_{n ∈ A} T_n(q)` is negative
and satisfies `k ^ 2 * S ^ 2 > N`. -/
def H2 : Prop :=
  ∃ k N₀ : ℕ, 1 ≤ k ∧ ∀ N : ℕ, N₀ ≤ N →
    ∀ A : Finset ℕ, 0 ∉ A → A.card = N →
      ∃ q : ℚ, -1 ≤ q ∧ q ≤ 1 ∧
        (∑ n ∈ A, (Polynomial.Chebyshev.T ℚ (n : ℤ)).eval q) < 0 ∧
        (N : ℚ) < (k : ℚ) ^ 2 * (∑ n ∈ A, (Polynomial.Chebyshev.T ℚ (n : ℤ)).eval q) ^ 2

theorem main : H1 → H2 → type_of% @Erdos510.erdos_510 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos510_erdos_510_R1
