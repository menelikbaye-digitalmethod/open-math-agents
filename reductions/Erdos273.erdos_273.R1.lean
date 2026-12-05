import FormalConjectures.ErdosProblems.«273»

-- Reduction Erdos273.erdos_273.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos273_erdos_273_R1

def H1 : Prop :=
  (
  ∃ (P : Finset ℕ) (a : ℕ → ℕ),
    P.Nonempty ∧
    (∀ p ∈ P, p.Prime ∧ 5 ≤ p) ∧
    ∀ n : ℕ, n < P.lcm (fun p => p - 1) →
      ∃ p ∈ P, n % (p - 1) = a p % (p - 1)
  ) →
  ∃ c : StrictCoveringSystem ℤ, ∀ i, ∃ (p : ℕ), p.Prime ∧ 5 ≤ p ∧
    c.moduli i = Ideal.span {↑(p - 1)}

def H2 : Prop :=
  ∃ (P : Finset ℕ) (a : ℕ → ℕ),
    P.Nonempty ∧
    (∀ p ∈ P, p.Prime ∧ 5 ≤ p) ∧
    ∀ n : ℕ, n < P.lcm (fun p => p - 1) →
      ∃ p ∈ P, n % (p - 1) = a p % (p - 1)

theorem main : H1 → H2 → type_of% @Erdos273.erdos_273 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos273_erdos_273_R1
