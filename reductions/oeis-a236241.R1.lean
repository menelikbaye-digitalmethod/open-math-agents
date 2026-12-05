import OMAStatements.S_oeis_a236241

-- Reduction oeis-a236241.R1 of oeis-a236241.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (20 ≤ n, n ≤ 160); H2 is the open tail n > 160.
-- Search (kit/search/tails.py, BPSW, every k enumerated): every n in the H1 range has a witness; the smallest-certificate witness needs primality of numbers with at most 7 digits. No counterexample up to 1000.
-- Past n≈160 the least-size witness C(2m,m)+prime(m) grows past 50 digits, so the finite range stops at 160.

namespace OMA.R_oeis_a236241_R1

open OMA.S_oeis_a236241

/-- Finite range: the statement for `20 ≤ n` and `n ≤ 160`. -/
def H1 : Prop := ∀ n : ℕ, 20 ≤ n → n ≤ 160 → 0 < a n

/-- Open tail: the statement for every `n > 160`. -/
def H2 : Prop := ∀ n : ℕ, 160 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236241.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 160
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a236241_R1
