import OMAStatements.S_oeis_a343384

-- Reduction oeis-a343384.R1: the statement of `main` split at n = 1000.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a343384: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1000`. A finite statement, proved in the Lean kernel from a packed
  witness table (one `decide` per `n`).
* `H2`: the same for every `n > 1000`. This is the open conjecture.
-/

namespace OMA.R_oeis_a343384_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 1000 → ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a ^ 3 / 3 + b ^ 3 / 4 + c ^ 3 / 5 + d ^ 6 / 6 = n

/-- The open part. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a ^ 3 / 3 + b ^ 3 / 4 + c ^ 3 / 5 + d ^ 6 / 6 = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343384.main := by
  intro h1 h2 n
  by_cases h : n ≤ 1000
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_oeis_a343384_R1
