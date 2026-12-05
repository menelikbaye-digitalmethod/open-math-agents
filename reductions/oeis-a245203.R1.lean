import OMAStatements.S_oeis_a245203

-- Reduction oeis-a245203.R1: the statement of `main` split at n = 1000.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a245203: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1000`. A finite statement, proved in the Lean kernel from a packed
  witness table (one `decide` per `n`).
* `H2`: the same for every `n > 1000`. This is the open conjecture.
-/

namespace OMA.R_oeis_a245203_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 1000 → ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime

/-- The open part. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a245203.main := by
  intro h1 h2 n
  by_cases h : n ≤ 1000
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_oeis_a245203_R1
