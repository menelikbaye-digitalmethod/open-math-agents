import OMAStatements.S_oeis_a273826

-- Reduction oeis-a273826.R1 of oeis-a273826.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 10000); H2 is the open tail n > 10000.
-- Search (kit/search/b34.py, exact representation counts): a(n) > 0 for n ≤ 2·10^4; every n with a(n) = 1 is of the listed 16^k·m form.
-- H1 is the finite range n ≤ 10000; H2 (n > 10000) is the open tail.

namespace OMA.R_oeis_a273826_R1

open OMA.S_oeis_a273826

/-- Finite range: the statement for `0 < n` and `n ≤ 10000`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 10000 → (0 < a n ∧ (a n = 1 → (∃ k m : ℕ, m ∈ ({1, 14, 56, 91, 184, 329, 355, 1016} : Finset ℕ) ∧ n = 16 ^ k * m)))

/-- Open tail: the statement for every `n > 10000`. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → (0 < a n ∧ (a n = 1 → (∃ k m : ℕ, m ∈ ({1, 14, 56, 91, 184, 329, 355, 1016} : Finset ℕ) ∧ n = 16 ^ k * m)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273826.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a273826_R1
