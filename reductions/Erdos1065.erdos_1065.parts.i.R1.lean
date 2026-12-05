import FormalConjectures.ErdosProblems.«1065»

-- Reduction Erdos1065.erdos_1065.parts.i.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos1065_erdos_1065_parts_i_R1

def H1 : Prop :=
  (
  ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ 5 ≤ p ∧ p.Prime ∧
    let t := (p - 1) / 2 ^ (p - 1).factorization 2
    t = 1 ∨ t.Prime
  ) →
  Set.Infinite {p | ∃ q k, p.Prime ∧ q.Prime ∧ p = 2^k * q + 1}

def H2 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ 5 ≤ p ∧ p.Prime ∧
    let t := (p - 1) / 2 ^ (p - 1).factorization 2
    t = 1 ∨ t.Prime

theorem main : H1 → H2 → type_of% @Erdos1065.erdos_1065.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1065_erdos_1065_parts_i_R1
