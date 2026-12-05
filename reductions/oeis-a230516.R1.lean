import OMAStatements.S_oeis_a230516

-- Reduction oeis-a230516.R1 of A230516.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a230516: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `5 < n ≤ 1000`. A finite statement, proved in the Lean kernel
  by trial division.
* `H2`: the same for every `n > 1000`. This is the open conjecture.
-/

namespace OMA.R_oeis_a230516_R1

open OMA.S_oeis_a230516

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 1000 →
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
      IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
      IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230516.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a230516_R1
