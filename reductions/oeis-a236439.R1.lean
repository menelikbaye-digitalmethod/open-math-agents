import OMAStatements.S_oeis_a236439

-- Reduction oeis-a236439.R1 of oeis-a236439.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (3 < n, n ≤ 1000); H2 is the open tail n > 1000.
-- Search (kit/search/b20.py, exact integers; sieve to 4·10^7): a witness exists for 4 ≤ n ≤ 2000.
-- H1 is the finite range n ≤ 1000; H2 (n > 1000) is the open tail.

namespace OMA.R_oeis_a236439_R1

open OMA.S_oeis_a236439

/-- Finite range: the statement for `3 < n` and `n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, 3 < n → n ≤ 1000 → ∃ k m : ℕ, 0 < k ∧ k + 2 < n ∧ 2 * m = 2 * k + Nat.totient (n - k) ∧ (q m ^ 2 + r m ^ 2).Prime

/-- Open tail: the statement for every `n > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ k m : ℕ, 0 < k ∧ k + 2 < n ∧ 2 * m = 2 * k + Nat.totient (n - k) ∧ (q m ^ 2 + r m ^ 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236439.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a236439_R1
