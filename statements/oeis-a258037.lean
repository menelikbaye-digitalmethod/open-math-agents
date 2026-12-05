import Mathlib

/-!
# A258037: gaps in a set selected by prime differences

Source: https://oeis.org/A258037
Credit: @stoyanov-x

OEIS A258037 consists of the positive integers `k` for which the `(k-1)`-st
forward difference of the initial primes is positive.  Its stated formula is

`D(prime(k), k-1) = sum_(i=0)^(k-1) (-1)^i prime(k-i) C(k-1,i)`.

The entry conjectures that all terms of the difference sequence of A258037
belong to `{1, 2, 3}`.  Equivalently, any two adjacent (consecutive selected)
terms of A258037 differ by one, two, or three.  The statement below uses this
adjacent-term form and does not require an explicit enumeration function.
-/

namespace OMA.S_oeis_a258037

/-- The alternating `(k-1)`-st difference of the initial primes. -/
noncomputable def primeDifference (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k,
    (-1 : ℤ) ^ i *
      (Nat.nth Nat.Prime (k - i - 1) : ℤ) *
        (Nat.choose (k - 1) i : ℤ)

/-- The positive integers belonging to OEIS A258037. -/
def inA258037 (k : ℕ) : Prop :=
  1 ≤ k ∧ 0 < primeDifference k

/-- `b` is the next term of A258037 after `a`. -/
def consecutiveTerms (a b : ℕ) : Prop :=
  inA258037 a ∧ inA258037 b ∧ a < b ∧
    ∀ k : ℕ, a < k → k < b → ¬ inA258037 k

/-- The gap conjecture recorded in OEIS A258037. -/
theorem main :
    ∀ a b : ℕ, consecutiveTerms a b → b - a = 1 ∨ b - a = 2 ∨ b - a = 3 := by
  sorry

end OMA.S_oeis_a258037
