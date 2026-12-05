import OMAStatements.S_oeis_a262982

-- Reduction oeis-a262982.R1 of oeis-a262982.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 < n, n ≤ 100000); H2 is the open tail n > 100000.
-- Search (kit/search/b34.py, exact representation counts): a(n) > 0 for 2 ≤ n ≤ 10^6, and a(n) = 1 exactly at the 15 listed n (largest 90285).
-- H1 is the finite range n ≤ 100000; H2 (n > 100000) is the open tail.

namespace OMA.R_oeis_a262982_R1

open OMA.S_oeis_a262982

/-- Finite range: the statement for `1 < n` and `n ≤ 100000`. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 100000 → 0 < a n ∧ (a n = 1 → n ∈ ({2, 6, 20, 26, 40, 82, 89, 105, 305, 416, 470, 725, 6135, 25430, 90285} : Finset ℕ))

/-- Open tail: the statement for every `n > 100000`. -/
def H2 : Prop := ∀ n : ℕ, 100000 < n → 0 < a n ∧ (a n = 1 → n ∈ ({2, 6, 20, 26, 40, 82, 89, 105, 305, 416, 470, 725, 6135, 25430, 90285} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262982.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 100000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a262982_R1
