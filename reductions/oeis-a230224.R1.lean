import OMAStatements.S_oeis_a230224

-- Reduction oeis-a230224.R1 of oeis-a230224.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (17 < n, n ≤ 3000); H2 is the open tail n > 3000.
-- Search (kit/search/b8.py, exact sieve + gmpy2): no counterexample for 17 < n ≤ 2·10^5.
-- H1 is the finite range n ≤ 3000; H2 (n > 3000) is the open tail.

namespace OMA.R_oeis_a230224_R1

open OMA.S_oeis_a230224

/-- Finite range: the statement for `17 < n` and `n ≤ 3000`. -/
def H1 : Prop := ∀ n : ℕ, 17 < n → n ≤ 3000 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n

/-- Open tail: the statement for every `n > 3000`. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230224.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a230224_R1
