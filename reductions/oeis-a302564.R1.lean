import OMAStatements.S_oeis_a302564

-- Reduction oeis-a302564.R1 of A302564: a(n) is the greatest prime p such that (2*n+1-p)/2 is prime.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a302564 (Lemoine's conjecture): a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `3 ≤ n ≤ 5000`. A finite statement, proved in the Lean kernel
  by trial division.
* `H2`: the same for every `n > 5000`. This is the open conjecture.
-/

namespace OMA.R_oeis_a302564_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 5000 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = p + 2 * q

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = p + 2 * q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a302564.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 5000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a302564_R1
