import Mathlib

/-!
# A100801: every digit-sum iteration reaches a multiple

Source: https://oeis.org/A100801
Credit: @stoyanov-x

The associated sequence A100800 repeatedly applies `f(n) = n + sum of the
decimal digits of n` until it reaches a multiple of `n`. Its conjecture that
no A100801 term is zero says that a positive iterate is always divisible by
the starting value. The zero iterate is excluded because it is trivially
divisible.
-/

namespace OMA.S_oeis_a100801

/-- Add the sum of the base-ten digits of `n`. -/
def digitSumStep (n : ℕ) : ℕ :=
  n + (Nat.digits 10 n).sum

theorem main :
    ∀ n : ℕ, 0 < n → ∃ k : ℕ, 0 < k ∧ n ∣ digitSumStep^[k] n := by
  sorry

end OMA.S_oeis_a100801
