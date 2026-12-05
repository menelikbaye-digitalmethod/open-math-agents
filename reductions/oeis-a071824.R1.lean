import OMAStatements.S_oeis_a071824

-- Reduction oeis-a071824.R1 of oeis-a071824.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (n > 1000, n ≤ 10000); H2 is the open tail n > 10000.
-- Search (kit/search/a071824.py, numpy sieve of largest prime factors): both inequalities hold for every 1000 < n ≤ 2·10^7.
-- H1 is the finite range n ≤ 10000; H2 (n > 10000) is the open tail.

namespace OMA.R_oeis_a071824_R1

open OMA.S_oeis_a071824

/-- Finite range: the statement for `n > 1000` and `n ≤ 10000`. -/
def H1 : Prop := ∀ n : ℕ, n > 1000 → n ≤ 10000 → (aSeq n : ℝ) - (n : ℝ) / 2 < -Real.sqrt (n : ℝ) ∧ (bSeq n : ℝ) - (n : ℝ) / 2 > Real.sqrt (n : ℝ)

/-- Open tail: the statement for every `n > 10000`. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → (aSeq n : ℝ) - (n : ℝ) / 2 < -Real.sqrt (n : ℝ) ∧ (bSeq n : ℝ) - (n : ℝ) / 2 > Real.sqrt (n : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a071824.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a071824_R1
