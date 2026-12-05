import OMAStatements.S_oeis_a236358

-- Reduction oeis-a236358.R1 of oeis-a236358.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (26 < n, n ≤ 1000); H2 is the open tail n > 1000.
-- Search (kit/search/tails.py, BPSW, every k enumerated): every n in the H1 range has a witness; the smallest-certificate witness needs primality of numbers with at most 29 digits. No counterexample up to 1000.
-- The witness primes have the form 2·3^j+1, so p-1 is fully factored and a Pocklington/Lucas certificate is direct.

namespace OMA.R_oeis_a236358_R1

open OMA.S_oeis_a236358

/-- Finite range: the statement for `26 < n` and `n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, 26 < n → n ≤ 1000 → 0 < a n

/-- Open tail: the statement for every `n > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236358.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a236358_R1
