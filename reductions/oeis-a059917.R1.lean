import OMAStatements.S_oeis_a059917

-- Reduction oeis-a059917.R1 of oeis-a059917.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (6 < n, n ≤ 11); H2 is the open tail n > 11.
-- Search (kit/search/a059917.py, gmpy2): every 6 < n ≤ 11 has a small prime factor p = k·2^(n+1)+1 of a(n): n=7: 257, 8: 12289, 9: 134382593, 10: 59393, 11: 790529.
-- So H1 (6 < n ≤ 11) has short divisibility certificates. H2 (n > 11) is the open tail; factors also found for n = 15, 19, 21, 26, 28, 29, 31, 32, 34, 36, 38, 39.

namespace OMA.R_oeis_a059917_R1

open OMA.S_oeis_a059917

/-- Finite range: the statement for `6 < n` and `n ≤ 11`. -/
def H1 : Prop := ∀ n : ℕ, 6 < n → n ≤ 11 → ¬ (a n).Prime

/-- Open tail: the statement for every `n > 11`. -/
def H2 : Prop := ∀ n : ℕ, 11 < n → ¬ (a n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a059917.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 11
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a059917_R1
