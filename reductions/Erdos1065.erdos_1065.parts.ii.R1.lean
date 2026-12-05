import FormalConjectures.ErdosProblems.«1065»

-- Reduction Erdos1065.erdos_1065.parts.ii.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos1065_erdos_1065_parts_ii_R1

def H1 : Prop :=
  (
  ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ 5 ≤ p ∧ p.Prime ∧
    let t := (p - 1) / (2 ^ (p - 1).factorization 2 * 3 ^ (p - 1).factorization 3)
    t = 1 ∨ t.Prime
  ) →
  Set.Infinite {p | ∃ q k l, p.Prime ∧ q.Prime ∧ p = 2^k * 3^l * q + 1}

def H2 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ 5 ≤ p ∧ p.Prime ∧
    let t := (p - 1) / (2 ^ (p - 1).factorization 2 * 3 ^ (p - 1).factorization 3)
    t = 1 ∨ t.Prime

theorem main : H1 → H2 → type_of% @Erdos1065.erdos_1065.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1065_erdos_1065_parts_ii_R1
