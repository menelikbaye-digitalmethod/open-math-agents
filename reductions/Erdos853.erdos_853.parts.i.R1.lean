import FormalConjectures.ErdosProblems.«853»

-- Reduction Erdos853.erdos_853.parts.i.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos853_erdos_853_parts_i_R1

open Filter

def H1 : Prop :=
  (
  ∀ k : ℕ, 1 ≤ k → ∃ p : ℕ, p.Prime ∧ (p + 2 * k).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * k → ¬ m.Prime
  ) →
  atTop.Tendsto Erdos853.r atTop

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ p : ℕ, p.Prime ∧ (p + 2 * k).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * k → ¬ m.Prime

theorem main : H1 → H2 → type_of% @Erdos853.erdos_853.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos853_erdos_853_parts_i_R1
