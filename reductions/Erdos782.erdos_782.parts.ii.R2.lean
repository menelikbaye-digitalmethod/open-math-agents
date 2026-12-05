import FormalConjectures.ErdosProblems.«782»

-- Reduction Erdos782.erdos_782.parts.ii.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos782_erdos_782_parts_ii_R2

def H1 : Prop :=
  (
  ∀ d : ℕ, ∃ (a : ℚ) (b : Fin d → ℚ), (∀ i : Fin d, b i ≠ 0) ∧
    ∀ ε : Finset (Fin d), ∃ q : ℚ, q ^ 2 = a + ∑ i ∈ ε, b i
  ) →
  ∀ d : ℕ, ∃ (a : ℤ) (b : Fin d → ℤ),
    (∀ i, b i ≠ 0) ∧ Erdos782.hilbertCube a b ⊆ {n : ℤ | IsSquare n}

def H2 : Prop :=
  ∀ d : ℕ, ∃ (a : ℚ) (b : Fin d → ℚ), (∀ i : Fin d, b i ≠ 0) ∧
    ∀ ε : Finset (Fin d), ∃ q : ℚ, q ^ 2 = a + ∑ i ∈ ε, b i

theorem main : H1 → H2 → type_of% @Erdos782.erdos_782.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos782_erdos_782_parts_ii_R2
