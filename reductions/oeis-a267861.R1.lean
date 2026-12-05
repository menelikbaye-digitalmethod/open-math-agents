import OMAStatements.S_oeis_a267861

-- Reduction oeis-a267861.R1: the statement of `main` split at n = 1000.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a267861: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1000`. A finite statement, proved in the Lean kernel from a packed
  witness table (one `decide` per `n`).
* `H2`: the same for every `n > 1000`. This is the open conjecture.
-/

namespace OMA.R_oeis_a267861_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 1000 → ∃ t u v w x y z : ℕ, t ≤ 1 ∧ u ≤ v ∧ 0 < v ∧ n = 2 * t + u ^ 4 + v ^ 4 + 2 * w ^ 4 + 3 * x ^ 4 + 4 * y ^ 4 + 6 * z ^ 4

/-- The open part. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ t u v w x y z : ℕ, t ≤ 1 ∧ u ≤ v ∧ 0 < v ∧ n = 2 * t + u ^ 4 + v ^ 4 + 2 * w ^ 4 + 3 * x ^ 4 + 4 * y ^ 4 + 6 * z ^ 4

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267861.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a267861_R1
