import OMAStatements.S_oeis_a230546

-- Reduction oeis-a230546.R1 of A230546: Least positive integer k <= n such that 2*k^2-1 is a prime and n - k is a square, or 0 if such an integer k does not exist.
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a230546: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 1001`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1001`. This is the open conjecture.
-/

namespace OMA.R_oeis_a230546_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 1001 →
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ (2 * k ^ 2 - 1).Prime ∧ IsSquare (n - k)

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → 1001 < n →
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ (2 * k ^ 2 - 1).Prime ∧ IsSquare (n - k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230546.main := by
  intro h1 h2 n hh0
  by_cases h : n ≤ 1001
  · exact h1 n hh0 h
  · exact h2 n hh0 (by omega)

end OMA.R_oeis_a230546_R1
