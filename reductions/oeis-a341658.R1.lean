import OMAStatements.S_oeis_a341658

-- Reduction oeis-a341658.R1
-- Credit: @advancedsuperintelligence

namespace OMA.R_oeis_a341658_R1

def H1 : Prop :=
  (13 : ℕ).Prime ∧ (13 ^ 2 - 1).divisors.card = 32 ∧
  (17 : ℕ).Prime ∧ (17 ^ 2 - 1).divisors.card = 32

def H2 : Prop :=
  ((13 : ℕ).Prime ∧ (13 ^ 2 - 1).divisors.card = 32 ∧
   (17 : ℕ).Prime ∧ (17 ^ 2 - 1).divisors.card = 32) →
  Set.Infinite {p : ℕ | p.Prime ∧ (p ^ 2 - 1).divisors.card = 32}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341658.main := by
  intro h1 h2
  exact h2 h1

end OMA.R_oeis_a341658_R1
