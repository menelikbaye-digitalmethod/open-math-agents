import OMAStatements.S_oeis_a258139

-- Reduction oeis-a258139.R1 of A258139: Number of ways to write n as p^2 + q with p and q both prime.
-- Credit: @stoyanov-x
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a258139_R1

/-- Every positive shift window of length six contains `p^2 + q`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

/-- Existence of a representation of `6 * k + 2` away from the exceptional set. -/
def H2 : Prop :=
  ∀ k : ℕ, k ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * k + 2

/-- Nonexistence of a representation at the exceptional indices. -/
def H3 : Prop :=
  ∀ k : ℕ, k ∈ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ) →
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * k + 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a258139.main := by
  intro h1 h2 h3
  refine ⟨h1, fun k => ⟨?_, h2 k⟩⟩
  intro hrep
  by_contra hnot
  exact h3 k (by simpa using hnot) hrep

end OMA.R_oeis_a258139_R1
