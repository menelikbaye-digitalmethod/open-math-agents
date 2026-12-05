import OMAStatements.S_oeis_a060324

-- Reduction oeis-a060324.R1 of A060324: for every n ≥ 1 there is a prime q with n(q+1) - 1 prime.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a060324: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `1 ≤ n ≤ 2000`. A finite statement, proved in the Lean kernel from a
  packed table of witnesses `q` (both primality claims by trial division).
* `H2`: the same for every `n > 2000`. This is the open conjecture.
-/

namespace OMA.R_oeis_a060324_R1

open OMA.S_oeis_a060324

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 2000 → ∃ q : ℕ, Good n q

/-- The open part. -/
def H2 : Prop := ∀ n : ℕ, 2000 < n → ∃ q : ℕ, Good n q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a060324.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 2000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a060324_R1
