import OMAStatements.S_oeis_a266948

-- Reduction oeis-a266948.R1: the statement of `main` split at n = 1000.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a266948: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1000`. A finite statement, proved in the Lean kernel from a packed
  witness table (one `decide` per `n`).
* `H2`: the same for every `n > 1000`. This is the open conjecture.
-/

namespace OMA.R_oeis_a266948_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 1000 → ∃ q r : ℕ, q.Prime ∧ (q + 2).Prime ∧ r.Prime ∧ q + 2 + r = 6 * n

/-- The open part. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ q r : ℕ, q.Prime ∧ (q + 2).Prime ∧ r.Prime ∧ q + 2 + r = 6 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266948.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a266948_R1
