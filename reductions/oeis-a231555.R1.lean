import OMAStatements.S_oeis_a231555

-- Reduction oeis-a231555.R1 of A231555: Number of ways to write n = x + y (x, y > 0) with x*(x + 1) + F(y) prime, where F(y) denotes the y-th Fibonacci number (A000045).
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a231555: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 58`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 58`. This is the open conjecture.
-/

namespace OMA.R_oeis_a231555_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 58 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x * (x + 1) + Nat.fib y).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → 58 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x * (x + 1) + Nat.fib y).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a231555.main := by
  intro h1 h2 n hh0
  by_cases h : n ≤ 58
  · exact h1 n hh0 h
  · exact h2 n hh0 (by omega)

end OMA.R_oeis_a231555_R1
