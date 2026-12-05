import Mathlib

/-!
# Smooth pronic numbers

Source: https://mathoverflow.net/questions/509588
Credit: @jarrettbranch

By Størmer's theorem, for each fixed `k` only finitely many `n(n+1)` have all prime factors among the
first `k` primes. The question: *The OEIS sequence A141399 tracks those n for which n(n+1) factors
as a product of powers of the first k primes, for some k, with all exponents being positive. Is
this sequence infinite?*

Conventions:
* The condition is: the set of prime factors of `n(n+1)` is exactly `{p_1, …, p_k}` for some `k`,
  where `p_i = Nat.nth Nat.Prime (i-1)`.
* `main` states the affirmative answer.
-/

namespace OMA.S_mo_509588

/-- `n` is in A141399: the prime factors of `n(n+1)` are exactly the first `k` primes, some `k`. -/
def InSeq (n : ℕ) : Prop :=
  ∃ k : ℕ, (n * (n + 1)).primeFactors = (Finset.range k).image (Nat.nth Nat.Prime)

/-- The question of mo-509588, in the affirmative. -/
theorem main : {n : ℕ | InSeq n}.Infinite := by
  sorry

end OMA.S_mo_509588
