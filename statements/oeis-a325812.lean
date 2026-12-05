import Mathlib

/-!
# OEIS A325812: Numbers k with gcd(usigma(k) - k, k - A048146(k)) = abs(k - A048146(k))

Source: https://oeis.org/A325812
Credit: Sudharsan Rajendiran

A325812 (offset 1, Antti Karttunen, May 2019) lists the numbers `k` such that
`gcd(A034448(k) - k, k - A048146(k)) = abs(k - A048146(k))`, where `A034448(k) = usigma(k)` is the sum
of the unitary divisors of `k` and `A048146(k) = sigma(k) - usigma(k)` is the sum of the non-unitary
divisors of `k`. The entry conjectures that after the initial term 1 all terms are even (which would
imply that there are no odd perfect numbers). We state: every `k > 1` with this property is even.

Conventions: `usigma(k)` is computed as `Prod_{p^e || k} (1 + p^e)`; `sigma(k)` is
`ArithmeticFunction.sigma 1 k`. The quantities are integers, and `gcd` is `Int.gcd` (as in the
entry's PARI program, `gcd(x, 0) = abs(x)`).
-/

namespace OMA.S_oeis_a325812

/-- A034448: the sum of the unitary divisors of `k`, `Prod_{p^e || k} (1 + p^e)`. -/
def usigma (k : ℕ) : ℕ := ∏ p ∈ k.primeFactors, (1 + p ^ k.factorization p)

/-- A048146: the sum of the non-unitary divisors of `k`, `sigma(k) - usigma(k)`. -/
def nonUnitarySigma (k : ℕ) : ℤ := (ArithmeticFunction.sigma 1 k : ℤ) - usigma k

/-- Membership in A325812. -/
def InSeq (k : ℕ) : Prop :=
  Int.gcd ((usigma k : ℤ) - k) ((k : ℤ) - nonUnitarySigma k) = ((k : ℤ) - nonUnitarySigma k).natAbs

theorem main : ∀ k : ℕ, 1 < k → InSeq k → Even k := by
  sorry

end OMA.S_oeis_a325812
