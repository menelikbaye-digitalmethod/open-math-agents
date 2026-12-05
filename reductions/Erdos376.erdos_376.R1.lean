import FormalConjectures.ErdosProblems.«376»

-- Reduction Erdos376.erdos_376.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos376_erdos_376_R1

def H1 : Prop :=
  (
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    (∀ k : ℕ, (n / 3 ^ k) % 3 ≤ 1) ∧
    (∀ k : ℕ, (n / 5 ^ k) % 5 ≤ 2) ∧
    (∀ k : ℕ, (n / 7 ^ k) % 7 ≤ 3)
  ) →
  { (n : ℕ) | n.centralBinom.Coprime 105 }.Infinite

def H2 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    (∀ k : ℕ, (n / 3 ^ k) % 3 ≤ 1) ∧
    (∀ k : ℕ, (n / 5 ^ k) % 5 ≤ 2) ∧
    (∀ k : ℕ, (n / 7 ^ k) % 7 ≤ 3)

theorem main : H1 → H2 → type_of% @Erdos376.erdos_376 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos376_erdos_376_R1
