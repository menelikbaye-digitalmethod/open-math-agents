import OMAStatements.S_oeis_a180493

-- Reduction oeis-a180493.R1 of oeis-a180493.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 1000); H2 is the open tail n > 1000.
-- Search (kit/search/b15.py, gmpy2/numpy): the iff matches for n ≤ 3000 (exact divisibility).
-- H1 is the finite range n ≤ 1000; H2 (n > 1000) is the open tail.

namespace OMA.R_oeis_a180493_R1

open OMA.S_oeis_a180493

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 1000 → (A180491 (prime n) ∣ (prime n).factorial ↔ n ∈ listed)

/-- Open tail: the statement for every `n > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → (A180491 (prime n) ∣ (prime n).factorial ↔ n ∈ listed)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a180493.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a180493_R1
