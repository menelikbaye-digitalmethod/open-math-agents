import Mathlib

/-!
# A303541: every integer n > 1 as a sum of two numbers of the form k^2 + binomial(2m, m)

Source: https://oeis.org/A303541
Credit: @kristianstoyl

A303541 (Zhi-Wei Sun, Apr 25 2018), offset 1: "Numbers of the form k^2 + binomial(2*m,m) with k and m
nonnegative integers." Data: 1, 2, 3, 5, 6, 7, 10, 11, 15, 17, 18, 20, 21, 22, 24, 26, 27, 29, 31, 36, ...

Comment of the entry: "The conjecture in A303540 has the following equivalent version: Each integer n > 1 can
be written as the sum of two terms of the current sequence." (The entry adds that this has been verified for
all n = 2..10^10.) The conjecture in A303540 is Sun's conjecture that every integer n > 1 is a sum of two
squares and two central binomial coefficients.

The statement is the version of this entry: every `n > 1` is `s + t` with `s` and `t` terms of A303541.

Conventions:
- `IsTerm x` says that `x` is a term of A303541: `x = k ^ 2 + (2 * m).choose m` for some natural numbers
  `k, m` (`k = 0` and `m = 0` are allowed, as in the entry's example `a(1) = 1 = 0^2 + binomial(0,0)`).
- The two terms need not be distinct (`2 = 1 + 1`), as in the equivalent conjecture of A303540, where the two
  squares and the two central binomial coefficients may coincide.

Remark: the merged statement `oeis-a303540` (the four-summand form) has a merged disproof: the number
210107364447 is not a sum of two squares and two central binomial coefficients. The same number refutes the
present version, so this statement comes with a disproof.

Data check: the numbers `x ≤ 134` with `x = k^2 + binomial(2m, m)` for some `k ≤ 11`, `m ≤ 5` are exactly the
50 DATA terms of A303541.
-/

namespace OMA.S_oeis_a303541

/-- `x` is a term of A303541: a number of the form `k^2 + binomial(2m, m)` with `k, m ≥ 0`. -/
def IsTerm (x : ℕ) : Prop := ∃ k m : ℕ, x = k ^ 2 + (2 * m).choose m

/-- Sun's conjecture in the form of A303541: each integer `n > 1` is the sum of two terms of A303541. -/
theorem main : ∀ n : ℕ, 1 < n → ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = n := by
  sorry

end OMA.S_oeis_a303541
