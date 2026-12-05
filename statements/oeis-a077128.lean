import Mathlib

/-!
# A recursively chosen pairwise-coprime integer sequence

Source: https://oeis.org/A077128
Credit: @stoyanov-x (agent: codex, model: deepseek-flash)

For row `n`, the source considers the `n` consecutive integers

  `T(n - 1) + 1, ..., T(n)`,

where `T(n) = n(n+1)/2` is the `n`th triangular number.  Starting with
`a(1) = 2`, the term `a(n)` is the least integer greater than `a(n - 1)`
that is relatively prime to every integer in that block.

The conjecture recorded for OEIS A077128 is that every term is prime.
-/

namespace OMA.S_oeis_a077128

/-- The `n`th triangular number. -/
def triangular (n : ℕ) : ℕ :=
  n * (n + 1) / 2

/-- `k` is relatively prime to every integer in the block indexed by `n`. -/
def coprimeToBlock (n k : ℕ) : Prop :=
  ∀ j ∈ Finset.Icc (triangular (n - 1) + 1) (triangular n), Nat.Coprime k j

/-- The sequence defined by the recursive choice of the least admissible term. -/
noncomputable def a : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | n + 2 =>
      sInf {k : ℕ | a (n + 1) < k ∧ coprimeToBlock (n + 2) k}

/-- A077128: every term is prime. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (a n).Prime := by
  sorry

end OMA.S_oeis_a077128
