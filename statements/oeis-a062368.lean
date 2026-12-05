import Mathlib

/-!
# A062368: Multiplicative with a(p^e) = (e+1)*(e+2)*(4*e+3)/6.

Status: open conjecture (R. J. Mathar, Aug 09 2012).

Source: https://oeis.org/A062368

Vladeta Jovovic's sequence (offset 1, data 1, 7, 7, 22, 7, 49, 7, 50, ...): the multiplicative function with
a(p^e) = (e+1)*(e+2)*(4*e+3)/6 at prime powers, i.e. a(n) is the product of these values over the prime
factorization of n (an empty product for n = 1).
Conjecture (R. J. Mathar, Aug 09 2012): this is the third inverse Mobius transform of the sequence 4^A001221(n),
where A001221(n) is the number of distinct primes dividing n, and the inverse Mobius transform of g is
n ↦ Sum_(d | n) g(d).
-/

namespace OMA.S_oeis_a062368

/-- a(n): the product of (e+1)*(e+2)*(4*e+3)/6 over the prime powers p^e exactly dividing n. -/
def a (n : ℕ) : ℕ := n.factorization.prod fun _ e => (e + 1) * (e + 2) * (4 * e + 3) / 6

/-- 4^A001221(n): 4 to the number of distinct prime factors of n. -/
def fourPowOmega (n : ℕ) : ℕ := 4 ^ n.primeFactors.card

/-- The inverse Mobius transform: n ↦ Sum_(d | n) g(d). -/
def invMobius (g : ℕ → ℕ) (n : ℕ) : ℕ := ∑ d ∈ n.divisors, g d

theorem main : ∀ n : ℕ, 0 < n → a n = invMobius (invMobius (invMobius fourPowOmega)) n := by
  sorry

end OMA.S_oeis_a062368
