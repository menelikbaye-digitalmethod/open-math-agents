import OMAStatements.S_oeis_a258140

-- Reduction oeis-a258140.R1 of A258140: Number of ways to write 6*n + 2 as p^2 + q with p and q both prime.
-- Credit: @stoyanov-x
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a258140_R1

/-- Existence of a representation away from the exceptional indices. -/
def H1 : Prop :=
  ∀ n : ℕ, n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q

/-- Nonexistence of a representation at the exceptional indices. -/
def H2 : Prop :=
  ∀ n : ℕ, n ∈ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ) →
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258140.main := by
  intro h1 h2 n
  constructor
  · intro hrep
    by_contra hnot
    exact h2 n (by simpa using hnot) hrep
  · exact h1 n

end OMA.R_oeis_a258140_R1
