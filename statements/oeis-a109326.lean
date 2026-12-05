import Mathlib

/-!
# OEIS A109326: smallest number needing n palindromes in the greedy palindrome representation

Source: https://oeis.org/A109326
Credit: Sudharsan Rajendiran

A109326(n) is the smallest positive number that requires `n` steps to be represented as a sum of
palindromes using the greedy algorithm (repeatedly subtract the largest palindrome `≤` the current
remainder, A261424, until a palindrome is reached; the number of palindromes used is A088601).
Data: 1, 10, 21, 1022, 101023, 1000101024. M. F. Hasler conjectured (Sep 2015) that
`a(n) = Sum_{0 <= k <= n-3} 10^(2^k+1) + n - 82` for `n > 2`. We state this with `a(n)` given as
the least element of `{m > 0 | m needs exactly n greedy palindromes}` (so the claim includes that
this set is nonempty and its least element is the stated number).

Conventions: palindromes are in base 10 (`Nat.digits 10 p` equals its reverse); the greedy step is
`x ↦ x - (largest palindrome ≤ x)`, and the number of steps of `m` is the least `k` with the
`k`-th iterate equal to `0` (each step subtracts one palindrome; for `x ≥ 1` the largest
palindrome `≤ x` is positive).
-/

namespace OMA.S_oeis_a109326

/-- `p` is a decimal palindrome. -/
def IsPal (p : ℕ) : Prop := Nat.digits 10 p = (Nat.digits 10 p).reverse

instance : DecidablePred IsPal := fun p => inferInstanceAs (Decidable (_ = _))

/-- The largest palindrome `≤ x`. -/
def lp (x : ℕ) : ℕ := Nat.findGreatest IsPal x

/-- One greedy step: subtract the largest palindrome `≤ x`. -/
def step (x : ℕ) : ℕ := x - lp x

/-- The number of palindromes used by the greedy representation of `m` (A088601). -/
noncomputable def numPal (m : ℕ) : ℕ := sInf {k : ℕ | step^[k] m = 0}

/-- Conjecture (Hasler): for `n > 2`, the least positive number needing `n` greedy palindromes is
`Sum_{k=0}^{n-3} 10^(2^k+1) + n - 82`. -/
theorem main :
    ∀ n : ℕ, 2 < n →
      IsLeast {m : ℕ | 0 < m ∧ numPal m = n} ((∑ k ∈ Finset.range (n - 2), 10 ^ (2 ^ k + 1)) + n - 82) := by
  sorry

end OMA.S_oeis_a109326
