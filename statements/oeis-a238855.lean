import Mathlib

/-!
# OEIS A238855: number of right-truncatable reversible primes in base n

Source: https://oeis.org/A238855
Credit: Sudharsan Rajendiran

Following A238850, in base `b` a number is a right-truncatable reversible prime iff it is prime,
the number obtained by reversing its base-`b` digits is prime, and, if it has more than one digit,
the prefix obtained by dropping its least significant digit has the same properties. A238855(n),
`n ≥ 2`, is the number of such primes in base `n`. Stanislav Sykora conjectured (Mar 2014) that in
any base the number of right-truncatable reversible primes is finite; we state that for every base
`b ≥ 2` the set of such primes is finite.

Conventions: unfolding the recursive definition, `p` qualifies iff every nonzero prefix
`p / b^k` is prime and has prime digit reversal; the reversal is
`Nat.ofDigits b (Nat.digits b q).reverse` (`Nat.digits` is little-endian).
-/

namespace OMA.S_oeis_a238855

/-- The number whose base-`b` digits are those of `q` reversed. -/
def rev (b q : ℕ) : ℕ := Nat.ofDigits b (Nat.digits b q).reverse

/-- `p` is a right-truncatable reversible prime in base `b`: every nonzero base-`b` prefix
`p / b^k` (including `p` itself) is a prime whose digit reversal is also prime. -/
def IsRTRP (b p : ℕ) : Prop :=
  0 < p ∧ ∀ k : ℕ, 0 < p / b ^ k → (p / b ^ k).Prime ∧ (rev b (p / b ^ k)).Prime

theorem main : ∀ b : ℕ, 2 ≤ b → Set.Finite {p : ℕ | IsRTRP b p} := by
  sorry

end OMA.S_oeis_a238855
