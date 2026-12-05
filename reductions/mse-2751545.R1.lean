import OMAStatements.S_mse_2751545

-- Reduction mse-2751545.R1: every 8n + 6 is a² + 2p with p prime.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# mse-2751545: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 3000`. A finite statement, proved in the Lean kernel from a packed
  witness table.
* `H2`: the same for every `n > 3000`. This is the open conjecture.
-/

namespace OMA.R_mse_2751545_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 3000 → ∃ a p : ℕ, p.Prime ∧ 8 * n + 6 = a ^ 2 + 2 * p

/-- The open part. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → ∃ a p : ℕ, p.Prime ∧ 8 * n + 6 = a ^ 2 + 2 * p

theorem main : H1 → H2 → type_of% @OMA.S_mse_2751545.main := by
  intro h1 h2 n
  by_cases h : n ≤ 3000
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_mse_2751545_R1
