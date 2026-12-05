import OMAStatements.S_oeis_a309655

-- Reduction oeis-a309655.R1 of A309655 (zeros of S(n) − F(n,m)).
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Search (kit/search/a309655.py, exact two-pointer over prefix sums of primes): for n ≤ 2·10^6 the only n
-- with F n m = S n for some m are 0, 2 and 532. H1 is the finite range n ≤ 1000; H2 (n > 1000) is the open tail.

namespace OMA.R_oeis_a309655_R1

open OMA.S_oeis_a309655

/-- Finite range: the statement for `n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 1000 → (a n = 0 ↔ n ∈ ({0, 2, 532} : Finset ℕ))

/-- Open tail: no zero beyond `1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → a n ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309655.main := by
  intro h1 h2 n
  by_cases hn : n ≤ 1000
  · exact h1 n hn
  · have hlt : 1000 < n := by omega
    constructor
    · intro h
      exact absurd h (h2 n hlt)
    · intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      omega

end OMA.R_oeis_a309655_R1
