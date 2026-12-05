import Mathlib

/-!
# OEIS A269781: smallest amicably refactorable partner of n

Source: https://oeis.org/A269781
Credit: Sudharsan Rajendiran

Distinct positive integers `m` and `k` are amicably refactorable if `numdiv(m)` divides `k` and
`numdiv(k)` divides `m`, where `numdiv = A000005` is the number of divisors. A269781(n) (offset 3) is the
smallest `k ≠ n` such that `(n, k)` is an amicably refactorable pair, or `0` if there is none. The
entry conjectures that the sequence contains no zeros, i.e. every `n ≥ 3` has an amicably
refactorable partner.

Conventions: `numdiv m` is `(Nat.divisors m).card`; partners are positive integers.
-/

namespace OMA.S_oeis_a269781

/-- `m` and `k` are amicably refactorable: distinct, `numdiv m ∣ k` and `numdiv k ∣ m`. -/
def AmicablyRefactorable (m k : ℕ) : Prop :=
  m ≠ k ∧ (Nat.divisors m).card ∣ k ∧ (Nat.divisors k).card ∣ m

theorem main : ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 0 < k ∧ AmicablyRefactorable n k := by
  sorry

end OMA.S_oeis_a269781
