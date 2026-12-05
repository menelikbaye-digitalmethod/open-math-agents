import FormalConjectures.ErdosProblems.«770»

-- Reduction Erdos770.erdos_770.parts.ii.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos770_erdos_770_parts_ii_R1

open Filter

def H1 : Prop :=
  (
  ∀ M : ℕ, 2 ≤ M → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ p : ℕ, p.Prime ∧ M < p ∧ ∀ i : ℕ, 2 ≤ i → i ≤ M → i ^ n % p = 1
  ) →
  liminf Erdos770.h atTop = ⊤

def H2 : Prop :=
  ∀ M : ℕ, 2 ≤ M → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ p : ℕ, p.Prime ∧ M < p ∧ ∀ i : ℕ, 2 ≤ i → i ≤ M → i ^ n % p = 1

theorem main : H1 → H2 → type_of% @Erdos770.erdos_770.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos770_erdos_770_parts_ii_R1
