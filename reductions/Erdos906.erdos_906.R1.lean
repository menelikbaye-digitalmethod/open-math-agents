import FormalConjectures.ErdosProblems.«906»

namespace OMA.R_Erdos906_erdos_906_R1

/--
Reduces Erdős Problem 906 (`d=61`: existence of an entire transcendental function `f : ℂ → ℂ`
such that for every strictly increasing sequence `n`, `{z | ∃ k, iteratedDeriv (n k) f z = 0}`
is dense in `ℂ`) by eliminating BOTH the universal quantifier over sequences `n : ℕ → ℕ` and
`Dense`: equivalently, every Gaussian rational disk `B(a + b * I, 1 / m)` contains a zero of
`iteratedDeriv N f` for ALL sufficiently large `N ≥ N₀`.
-/
def H1 : Prop :=
  (∃ f : ℂ → ℂ, Transcendental (Polynomial ℂ) f ∧ Differentiable ℂ f ∧
    ∀ (a b : ℚ) (m : ℕ), 1 ≤ m → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ z : ℂ, ‖z - ((a : ℝ) + (b : ℝ) * Complex.I)‖ < 1 / (m : ℝ) ∧
        iteratedDeriv N f z = 0) →
  ∃ f : ℂ → ℂ, Transcendental (Polynomial ℂ) f ∧
    Differentiable ℂ f ∧ ∀ n : ℕ → ℕ, StrictMono n →
    Dense { z : ℂ | ∃ k, iteratedDeriv (n k) f z = 0 }

def H2 : Prop :=
  ∃ f : ℂ → ℂ, Transcendental (Polynomial ℂ) f ∧ Differentiable ℂ f ∧
    ∀ (a b : ℚ) (m : ℕ), 1 ≤ m → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ z : ℂ, ‖z - ((a : ℝ) + (b : ℝ) * Complex.I)‖ < 1 / (m : ℝ) ∧
        iteratedDeriv N f z = 0

theorem main : H1 → H2 → type_of% @Erdos906.erdos_906 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos906_erdos_906_R1
