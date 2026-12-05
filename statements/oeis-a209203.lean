import Mathlib

/-!
# A209203: Values of the difference d for 4 primes in geometric-arithmetic progression with the minimal sequence {5*5^j + j*d}, j = 0 to 3.

Source: https://oeis.org/A209203
Credit: @sobrien032

"This sequence is infinite on Dickson's conjecture. [Charles R Greathouse IV, Mar 12 2012]"

A209203 lists in increasing order the positive differences `d` for which all four terms
`5 * 5^j + j * d`, for `j = 0, 1, 2, 3`, are prime. The term at `j = 0` is 5, so this
agrees with the entry's test on `d + 25`, `2*d + 125` and `3*d + 625`. The offset is
`1,1`: indexing starts at 1, and the first term `a(1) = 6` is already greater than 1
in absolute value. Zero would give the composite term 25. Infinitude is expressed by
the infinitude of the set of differences listed without repetition.

Dickson's conjecture ranges over all finite families of linear forms with integer
coefficients and positive slopes. Admissibility means that each positive prime fails to
divide the product of the forms at some integer input. The conjecture gives infinitely
many positive integer inputs at which every value is a positive prime. In Lean those
inputs are positive naturals, and `Nat.Prime` of the integer value's `toNat` expresses
positive primality since nonpositive values map to zero.
-/

namespace OMA.S_oeis_a209203

/-- The positive differences in A209203. -/
def differences : Set ℕ :=
  {d | 0 < d ∧ ∀ j : Fin 4, (5 * 5 ^ j.val + j.val * d).Prime}

/-- Dickson's conjecture for finite families of positive-slope integer linear forms. -/
def DicksonConjecture : Prop :=
  ∀ (k : ℕ) (a b : Fin k → ℤ),
    (∀ i, 0 < a i) →
    (∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ ((p : ℤ) ∣ ∏ i, (a i * n + b i))) →
    {n : ℕ | 0 < n ∧ ∀ i, (a i * (n : ℤ) + b i).toNat.Prime}.Infinite

/-- A209203 is infinite assuming Dickson's conjecture. -/
theorem main : DicksonConjecture → differences.Infinite := by
  sorry

end OMA.S_oeis_a209203
