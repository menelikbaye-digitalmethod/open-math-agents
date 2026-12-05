import OMAStatements.S_oeis_a167790

-- Reduction oeis-a167790.R1 of oeis-a167790.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 500); H2 is the open tail n > 500.
-- Search (kit/search/b14.py, gmpy2 + numpy): a witness k exists for 1 ≤ n ≤ 3056 (k < 2·10^5).
-- H1 is the finite range n ≤ 500; H2 (n > 500) is the open tail.

namespace OMA.R_oeis_a167790_R1

open OMA.S_oeis_a167790

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 500`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 500 → ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k

/-- Open tail: the statement for every `n > 500`. -/
def H2 : Prop := ∀ n : ℕ, 500 < n → ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a167790.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 500
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a167790_R1
