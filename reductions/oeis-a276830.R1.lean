import OMAStatements.S_oeis_a276830

-- Reduction oeis-a276830.R1 of oeis-a276830.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 100000); H2 is the open tail n > 100000.
-- Search (kit/search/b35.py, exact representation counts): a(n) > 0 throughout and every n with a(n) = 1 is in the statement's exception set, checked for n ≤ 10^6 (the n with a(n) = 1 match the listed set exactly).
-- H1 is the finite range n ≤ 100000; H2 (n > 100000) is the open tail.

namespace OMA.R_oeis_a276830_R1

open OMA.S_oeis_a276830

/-- Finite range: the statement for `0 < n` and `n ≤ 100000`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 100000 → ((1 < n → 0 < a n) ∧ (a n = 1 → n ∈ ({2, 3, 4, 9, 17, 21, 25, 33, 49, 109, 169, 189, 361, 841, 961, 12769, 19321} : Finset ℕ)))

/-- Open tail: the statement for every `n > 100000`. -/
def H2 : Prop := ∀ n : ℕ, 100000 < n → ((1 < n → 0 < a n) ∧ (a n = 1 → n ∈ ({2, 3, 4, 9, 17, 21, 25, 33, 49, 109, 169, 189, 361, 841, 961, 12769, 19321} : Finset ℕ)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276830.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 100000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a276830_R1
