import OMAStatements.S_oeis_a268197

-- Reduction oeis-a268197.R1 of oeis-a268197.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 10000); H2 is the open tail n > 10000.
-- Search (kit/search/b34.py, exact representation counts): a(n) > 0 for n ≤ 3·10^4; every n with a(n) = 1 is in the listed set or 4^k·{1,31,34}.
-- H1 is the finite range n ≤ 10000; H2 (n > 10000) is the open tail.

namespace OMA.R_oeis_a268197_R1

open OMA.S_oeis_a268197

/-- Finite range: the statement for `0 < n` and `n ≤ 10000`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 10000 → (0 < a n ∧ (a n = 1 → n ∈ ({3, 7, 15, 23, 43, 55, 463} : Finset ℕ) ∨ (∃ k m : ℕ, m ∈ ({1, 31, 34} : Finset ℕ) ∧ n = 4 ^ k * m)))

/-- Open tail: the statement for every `n > 10000`. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → (0 < a n ∧ (a n = 1 → n ∈ ({3, 7, 15, 23, 43, 55, 463} : Finset ℕ) ∨ (∃ k m : ℕ, m ∈ ({1, 31, 34} : Finset ℕ) ∧ n = 4 ^ k * m)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268197.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a268197_R1
