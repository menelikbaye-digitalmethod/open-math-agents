import FormalConjectures.ErdosProblems.«887»

-- Reduction Erdos887.erdos_887.parts.ii.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos887_erdos_887_parts_ii_R1

open Filter Finset Real

def H1 : Prop :=
  (
  ∃ K : ℕ, ∀ M : ℕ, 1 ≤ M → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ((n.divisors).filter fun d => n < d ^ 2 ∧ (d ^ 2 - n) ^ 4 < M * n ^ 3).card ≤ K
  ) →
  ∃ K, ∀ C > (0 : ℝ), ∀ᶠ n in atTop,
    #{ d ∈ Ioo ⌊√n⌋₊ ⌈√n + C * n^((1 : ℝ) / 4)⌉₊ | d ∣ n } ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ M : ℕ, 1 ≤ M → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ((n.divisors).filter fun d => n < d ^ 2 ∧ (d ^ 2 - n) ^ 4 < M * n ^ 3).card ≤ K

theorem main : H1 → H2 → type_of% @Erdos887.erdos_887.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos887_erdos_887_parts_ii_R1
