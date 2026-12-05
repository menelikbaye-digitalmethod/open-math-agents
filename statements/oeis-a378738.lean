import Mathlib

/-!
# OEIS A378738: primitively abundant k with A378665(k) > A378664(k)

Source: https://oeis.org/A378738
Credit: Sudharsan Rajendiran

A378738 lists the primitively abundant numbers `k` (A091191: abundant numbers having no abundant
proper divisor) for which A378665(k) > A378664(k). Here A378665(k) is the greatest non-abundant
divisor of `k`, and A378664(k) is the greatest divisor `d` of `k` such that
`sigma(d) ≤ 2d < A003961(d)`, or `1` if no such divisor exists, where A003961 is fully
multiplicative with `A003961(p) = nextprime(p)`. The entry conjectures:
`A001222(a(n)) = 3` if and only if `3 ∣ a(n)`. We state: for every term `k`,
`Ω(k) = 3 ↔ 3 ∣ k`.

Conventions: `sigma` is `ArithmeticFunction.sigma 1`; abundant means `sigma(k) > 2k`, and
non-abundant means `sigma(d) ≤ 2d`. `nextprime(p)` is the least prime greater than `p`, and
A003961(d) is the product over the prime factorization of `d` of `nextprime(p)^e`.
`Ω = ArithmeticFunction.cardFactors` counts prime factors with multiplicity (A001222).
The greatest divisors are taken as `Finset.sup` over the divisors of `k` (`k ≥ 1`).
-/

namespace OMA.S_oeis_a378738

/-- The least prime greater than `p`. -/
noncomputable def nextPrime (p : ℕ) : ℕ := sInf {q : ℕ | q.Prime ∧ p < q}

/-- A003961: the fully multiplicative prime shift `p ↦ nextprime(p)`. -/
noncomputable def primeShift (d : ℕ) : ℕ := d.factorization.prod fun p e => nextPrime p ^ e

/-- `d` is non-abundant: `sigma(d) ≤ 2d`. -/
def NonAbundant (d : ℕ) : Prop := ArithmeticFunction.sigma 1 d ≤ 2 * d

/-- A091191: abundant numbers having no abundant proper divisor. -/
def PrimAbundant (k : ℕ) : Prop :=
  2 * k < ArithmeticFunction.sigma 1 k ∧ ∀ d ∈ k.properDivisors, NonAbundant d

open Classical in
/-- A378665(k): the greatest non-abundant divisor of `k`. -/
noncomputable def A378665 (k : ℕ) : ℕ := (k.divisors.filter NonAbundant).sup id

open Classical in
/-- A378664(k): the greatest divisor `d` of `k` with `sigma(d) ≤ 2d < A003961(d)`, or `1`. -/
noncomputable def A378664 (k : ℕ) : ℕ :=
  max 1 ((k.divisors.filter fun d => NonAbundant d ∧ 2 * d < primeShift d).sup id)

/-- Membership in A378738. -/
def InSeq (k : ℕ) : Prop := 1 ≤ k ∧ PrimAbundant k ∧ A378664 k < A378665 k

theorem main :
    ∀ k : ℕ, InSeq k → (ArithmeticFunction.cardFactors k = 3 ↔ 3 ∣ k) := by
  sorry

end OMA.S_oeis_a378738
