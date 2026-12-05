import OMAStatements.S_oeis_a232186

-- Reduction oeis-a232186.R1: the statement of `main` split at n = 100.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a232186: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 100`. A finite statement, proved in the Lean kernel from a packed
  witness table (one `decide` per `n`).
* `H2`: the same for every `n > 100`. This is the open conjecture.
-/

namespace OMA.R_oeis_a232186_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n ≤ 100 → ∃ p q : ℕ, 0 < q ∧ n = p + q ∧ p.Prime ∧ (p ^ 3 + n * q ^ 2).Prime

/-- The open part. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → ∃ p q : ℕ, 0 < q ∧ n = p + q ∧ p.Prime ∧ (p ^ 3 + n * q ^ 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a232186.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 100
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a232186_R1
