import Mathlib

/-!
# OEIS A387160: terms of the form prime * m^2 in A351554

Source: https://oeis.org/A387160
Credit: Sudharsan Rajendiran

A351554 lists the numbers `k` such that there are no odd prime factors `p` of `sigma(k)` such that
`p` does not divide `A003961(k)` and `valuation(k, p)` differs from `valuation(sigma(k), p)`; here
A003961 is fully multiplicative with `A003961(p) = nextprime(p)`. A387160 lists the terms of A351554
of the form `prime * m^2`. The entry (Antti Karttunen) conjectures: this sequence has no common terms
with A228058, the odd numbers of the form `p^(1+4k) * r^2` with `p` a prime of the form `1+4m`,
`r > 1` and `gcd(p, r) = 1` (Euler's form of odd perfect numbers).

Conventions: `sigma = ArithmeticFunction.sigma 1`; `nextprime p = Nat.nth Nat.Prime (Nat.primeCounting p)`
for prime `p` (the prime following `p`), and A003961 is the product over the prime factorization;
valuations are `padicValNat`. Terms of A351554 are positive integers. The definitions reproduce the
listed terms of A351554 and A387160 (checked numerically).
-/

namespace OMA.S_oeis_a387160

/-- The prime following the prime `p`. -/
noncomputable def nextPrime (p : ℕ) : ℕ := Nat.nth Nat.Prime (Nat.primeCounting p)

/-- A003961: fully multiplicative with `p ↦ nextprime(p)` on primes. -/
noncomputable def A003961 (n : ℕ) : ℕ := n.factorization.prod fun p e => nextPrime p ^ e

/-- Membership in A351554. -/
def InA351554 (k : ℕ) : Prop :=
  1 ≤ k ∧ ¬ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ ArithmeticFunction.sigma 1 k ∧ ¬ p ∣ A003961 k ∧
    padicValNat p k ≠ padicValNat p (ArithmeticFunction.sigma 1 k)

/-- Membership in A387160: a term of A351554 of the form `prime * m^2`. -/
def InA387160 (k : ℕ) : Prop :=
  InA351554 k ∧ ∃ p m : ℕ, p.Prime ∧ k = p * m ^ 2

/-- Membership in A228058: odd numbers `p^(1+4j) * r^2`, `p ≡ 1 (mod 4)` prime, `r > 1`,
`gcd(p, r) = 1`. -/
def InA228058 (x : ℕ) : Prop :=
  Odd x ∧ ∃ p j r : ℕ, p.Prime ∧ p % 4 = 1 ∧ 1 < r ∧ Nat.Coprime p r ∧ x = p ^ (1 + 4 * j) * r ^ 2

/-- A387160 has no common terms with A228058. -/
theorem main : ∀ k : ℕ, InA387160 k → ¬ InA228058 k := by
  sorry

end OMA.S_oeis_a387160
