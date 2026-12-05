import OMAStatements.S_oeis_a364969

/-!
# A364969 via the occurrences of 1

Every even-indexed term `a(n) = a(a(n-1))` repeats an earlier value, so each odd-indexed term
`a(n)` with `n ≥ 3` (the number of earlier occurrences of `a(n-1)`) is at least `2`. Hence after
`a(1)` the value `1` occurs only at even positions, and right after the `k`-th occurrence of `1`
the sequence writes `k`. So if `1` occurs infinitely often, every positive integer appears (H1,
proved). H2, the open remainder, is that `1` occurs infinitely often.
-/
namespace OMA.R_oeis_a364969_R1
open OMA.S_oeis_a364969

/-- Proved part: if `1` occurs infinitely often, every positive integer is a term. -/
def H1 : Prop :=
  Set.Infinite {n : ℕ | a n = 1} → ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k

/-- Open part: the value `1` occurs infinitely often in A364969. -/
def H2 : Prop :=
  Set.Infinite {n : ℕ | a n = 1}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364969.main := by
  intro h1 h2
  exact h1 h2

end OMA.R_oeis_a364969_R1

