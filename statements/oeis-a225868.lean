import Mathlib

/-!
# OEIS A225868: numbers m with max_k #{d > 1 : d | m+k, k | m+d} = 3

Source: https://oeis.org/A225868
Credit: Sudharsan Rajendiran

A225868 lists the numbers `m` for which the maximum, over `2 ≤ k ≤ (m-2)/2`, of the number of
divisors `d > 1` of `m + k` with `k ∣ m + d` equals `3`. The entry (Vladimir Shevelev) conjectures that
all primes of the sequence are Chen primes (A109611), i.e. for every prime `p` in the sequence, `p + 2`
is either a prime or a semiprime.

Conventions: the upper bound `(m-2)/2` is floor division in `ℕ` (as in the Mathematica program);
the maximum over an empty range is `0` (`Finset.sup`); semiprime means that the list of prime factors
counted with multiplicity has length `2`.
-/

namespace OMA.S_oeis_a225868

/-- The number of divisors `d > 1` of `m + k` such that `k ∣ m + d`. -/
def cnt (m k : ℕ) : ℕ :=
  ((m + k).divisors.filter (fun d => 1 < d ∧ k ∣ m + d)).card

/-- `f m = max_{2 ≤ k ≤ (m-2)/2} cnt m k` (and `0` if the range is empty). -/
def f (m : ℕ) : ℕ :=
  (Finset.Icc 2 ((m - 2) / 2)).sup (cnt m)

/-- `m` is a term of A225868. -/
abbrev InSeq (m : ℕ) : Prop := f m = 3

/-- Shevelev's conjecture: every prime of A225868 is a Chen prime. -/
theorem main : ∀ m : ℕ, InSeq m → m.Prime →
    (m + 2).Prime ∨ (m + 2).primeFactorsList.length = 2 := by
  sorry

end OMA.S_oeis_a225868
