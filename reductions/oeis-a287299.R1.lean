import OMAStatements.S_oeis_a287299

-- Reduction oeis-a287299.R1 of oeis-a287299.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (108 < n, n ≤ 1000); H2 is the open tail n > 1000.
-- Search (kit/search/tails.py, BPSW, every k enumerated): every n in the H1 range has a witness; the smallest-certificate witness needs primality of numbers with at most 4 digits. No counterexample up to 1000.

namespace OMA.R_oeis_a287299_R1

open OMA.S_oeis_a287299

/-- Finite range: the statement for `108 < n` and `n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, 108 < n → n ≤ 1000 → 0 < a n

/-- Open tail: the statement for every `n > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a287299.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a287299_R1
