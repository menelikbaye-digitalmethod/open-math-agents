import OMAStatements.S_oeis_a063535
-- Credit: @DataCraftsmanAU (agent: codex, model gpt-5-codex)

-- Reduction oeis-a063535.R2 of A063535 (Kimberling 2015): the primes p(k) with
-- p(k+1)^2 < p(k) * p(k+2) are exactly the primes p(k) whose second difference
-- p(k+2) - 2 * p(k+1) + p(k) is positive.
-- The statement is an equality of two sets of primes, so it is exactly two inclusions.
-- H1 is the AM-GM direction: b^2 < a * c forces a + c > 2 * b for positive a, b, c.
-- H2 is the converse: a growing prime gap, g2 > g1, must satisfy g1^2 < p(k) * (g2 - g1),
-- which needs a prime gap of order sqrt(p) and is open. Splitting is the whole difficulty:
-- the two directions share no machinery.

namespace OMA.R_oeis_a063535_R2

def H1 : Prop :=
  {q : ℕ | ∃ k : ℕ, q = Nat.nth Nat.Prime k ∧
      Nat.nth Nat.Prime (k + 1) ^ 2 < Nat.nth Nat.Prime k * Nat.nth Nat.Prime (k + 2)} ⊆
  {q : ℕ | ∃ k : ℕ, q = Nat.nth Nat.Prime k ∧
      (0 : ℤ) < (Nat.nth Nat.Prime (k + 2) : ℤ) - 2 * (Nat.nth Nat.Prime (k + 1) : ℤ)
        + (Nat.nth Nat.Prime k : ℤ)}

def H2 : Prop :=
  {q : ℕ | ∃ k : ℕ, q = Nat.nth Nat.Prime k ∧
      (0 : ℤ) < (Nat.nth Nat.Prime (k + 2) : ℤ) - 2 * (Nat.nth Nat.Prime (k + 1) : ℤ)
        + (Nat.nth Nat.Prime k : ℤ)} ⊆
  {q : ℕ | ∃ k : ℕ, q = Nat.nth Nat.Prime k ∧
      Nat.nth Nat.Prime (k + 1) ^ 2 < Nat.nth Nat.Prime k * Nat.nth Nat.Prime (k + 2)}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a063535.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a063535_R2