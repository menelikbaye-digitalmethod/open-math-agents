import OMAStatements.S_oeis_a220272

-- Reduction oeis-a220272.R1: the statement of `main` split at n = 1000.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a220272: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1000`. A finite statement, proved in the Lean kernel from a packed
  witness table (one `decide` per `n`).
* `H2`: the same for every `n > 1000`. This is the open conjecture.
-/

namespace OMA.R_oeis_a220272_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n ≤ 1000 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

/-- The open part. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a220272.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a220272_R1
