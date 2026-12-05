import OMAStatements.S_oeis_a084162

/-!
# OEIS A084162: an integer core with `Nat.log 3`

The first part bounds the record gap `a(n)` by `2 (log p)^2` for its end prime `p`, using the natural
logarithm. `H2` is the integer core: `a(n) < 2 (log₃ p)^2` with `log₃ = Nat.log 3`, together with
the unchanged second part. `H1` is the bridge: `3^(log₃ p) ≤ p` and `log 3 > 1` give
`log₃ p ≤ log p`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a084162_R1

open OMA.S_oeis_a084162

/-- Integer core: the gap bound with `Nat.log 3` in place of the natural logarithm, and the second part. -/
def H2 : Prop :=
  (∀ n : ℕ, a n < 2 * Nat.log 3 (endPrime n) ^ 2) ∧
    ∀ n : ℕ, 2 < n → a n < 2 * n ^ 2

/-- Bridge: the integer core gives the statement with the natural logarithm. -/
def H1 : Prop :=
  ((∀ n : ℕ, a n < 2 * Nat.log 3 (endPrime n) ^ 2) ∧
    ∀ n : ℕ, 2 < n → a n < 2 * n ^ 2) →
  (∀ n : ℕ, (a n : ℝ) < 2 * Real.log (endPrime n) ^ 2) ∧
    ∀ n : ℕ, 2 < n → a n < 2 * n ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084162.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a084162_R1
