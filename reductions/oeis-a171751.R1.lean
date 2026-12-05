import OMAStatements.S_oeis_a171751

-- Reduction oeis-a171751.R1 of A171751: Maximum k with 1 <= k <= n such that nk + 1 is prime (or 0 if no such prime exists).
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a171751: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1000`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1000`. This is the open conjecture.
-/

namespace OMA.R_oeis_a171751_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 1000 →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 1000 < n →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a171751.main := by
  intro h1 h2 n hh0
  by_cases h : n ≤ 1000
  · exact h1 n hh0 h
  · exact h2 n hh0 (by omega)

end OMA.R_oeis_a171751_R1
