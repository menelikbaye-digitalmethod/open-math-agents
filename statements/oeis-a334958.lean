import Mathlib

/-!
# A334958: GCD of consecutive terms of the factorial times the alternating harmonic series.

Source: https://oeis.org/A334958
Credit: @sobrien032

The OEIS entry (Petros Hadjicostas, 2020, revision 45) has offset 1. Its sequence
takes the nonnegative GCD of the consecutive integers `b(n)` and `b(n+1)`,
where `b(n) = A024167(n) = n! H'(n)`. In the two sums below, index `i` stands
for `k-1`, so the sign `(-1)^i` equals `(-1)^(k+1)`. In the integer sum for
`b(n)`, each division of `n!` by `i+1` is exact.

"Conjecture: a(n) = n! * Product{p <= n} p^min(0, vp(H'(n))), where the product ranges over primes p, H'(n) = Sum{k=1..n} (-1)^(k+1)/k, and vp(r) is the p-adic valuation of rational r (checked for n < 1100)."

The equality is in the rationals, with the natural GCD and factorial coerced
to rationals. The exponent is an integer, and `padicValRat` is the valuation
of the numerator minus that of the denominator in reduced terms. The sum
`H'(n)` is positive in the stated range. Each pair of summands beginning at
an odd denominator has positive sum, and any unpaired final term is positive.
The product is over every prime at most `n`, including `n` when prime. An
empty product is 1. The bound `n < 1100` records the numerical check, and
the conjecture ranges over all indices from the offset onward.

The entry also conjectures that A025527(n) divides a(n) for every n at least 1,
that A025527(n) equals a(n) infinitely often, and that a(n)/a(n-1) equals
A048671(n) infinitely often for n at least 2. Those are separate claims.
-/

namespace OMA.S_oeis_a334958

open scoped BigOperators

/-- The alternating harmonic sum through the term with denominator `n`. -/
def alternatingHarmonic (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, (-1 : ℚ) ^ i / (i + 1 : ℕ)

/-- A024167(n), obtained by multiplying each term of the alternating harmonic sum by `n!`. -/
def b (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, (-1 : ℤ) ^ i * ((n.factorial / (i + 1) : ℕ) : ℤ)

/-- A334958(n), the GCD of the two consecutive terms of A024167. -/
def a (n : ℕ) : ℕ := Int.gcd (b n) (b (n + 1))

/-- The primes at most `n`. -/
def primesUpTo (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter Nat.Prime

theorem main : ∀ n : ℕ, 1 ≤ n →
    (a n : ℚ) = (n.factorial : ℚ) *
      ∏ p ∈ primesUpTo n, (p : ℚ) ^ min 0 (padicValRat p (alternatingHarmonic n)) := by
  sorry

end OMA.S_oeis_a334958
