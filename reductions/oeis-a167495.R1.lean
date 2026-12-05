import OMAStatements.S_oeis_a167495

-- Reduction oeis-a167495.R1 of oeis-a167495.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 3000); H2 is the open tail n > 3000.
-- Search (kit/search/b14.py, gmpy2 + numpy): the statement holds at every record of d for n ≤ 10^6.
-- H1 is the finite range n ≤ 3000; H2 (n > 3000) is the open tail.

namespace OMA.R_oeis_a167495_R1

open OMA.S_oeis_a167495

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 3000`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 3000 → (∀ m : ℕ, 1 ≤ m → m < n → d m < d n) → 3 < d n → (d n).Prime ∧ (d n - 2).Prime

/-- Open tail: the statement for every `n > 3000`. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → (∀ m : ℕ, 1 ≤ m → m < n → d m < d n) → 3 < d n → (d n).Prime ∧ (d n - 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a167495.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a167495_R1
