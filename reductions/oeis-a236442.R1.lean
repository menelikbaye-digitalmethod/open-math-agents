import OMAStatements.S_oeis_a236442

-- Reduction oeis-a236442.R1 of oeis-a236442.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (2 < n, n ≤ 1000); H2 is the open tail n > 1000.
-- Search (kit/search/b20.py, exact integers; sieve to 4·10^7): a witness exists for 3 ≤ n ≤ 3000.
-- H1 is the finite range n ≤ 1000; H2 (n > 1000) is the open tail.

namespace OMA.R_oeis_a236442_R1

open OMA.S_oeis_a236442

/-- Finite range: the statement for `2 < n` and `n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n ≤ 1000 → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (q k + r m).Prime

/-- Open tail: the statement for every `n > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (q k + r m).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236442.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a236442_R1
