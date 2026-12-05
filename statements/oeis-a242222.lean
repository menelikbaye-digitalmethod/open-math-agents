import Mathlib

/-!
# OEIS A242222: harmonic numbers as primitive roots

Source: https://oeis.org/A242222 (OEIS Foundation, CC BY-SA 4.0).

Entry: Number of primes p <= (prime(n)+1)/2 such that the harmonic number
H(p-1) = sum_{0<k<p} 1/k is a primitive root modulo prime(n).

Conjecture (Zhi-Wei Sun, May 08 2014): a(n) > 0 for all n > 3. In other words,
for any prime p > 5, there exists a prime q <= (p+1)/2 such that the harmonic
number H(q-1) = sum_{0<k<q} 1/k is a primitive root modulo p.

Formalization notes:
* We state the "in other words" form, over all primes p > 5 (prime(n) > 5 iff
  n > 3).
* Since q ≤ (p+1)/2 < p, every denominator 0 < k < q is invertible modulo p, so
  H(q-1) modulo p is the sum of the inverses `(k : ZMod p)⁻¹`.
* "Primitive root modulo p" is `IsPrimitiveRoot h (p - 1)` in `ZMod p`, i.e. h
  has multiplicative order p - 1. (`(p + 1) / 2` is exact as p is odd.)
-/

namespace OMA.S_oeis_a242222

/-- H(q-1) = sum_{0<k<q} 1/k, reduced modulo p. -/
def harmonicMod (p q : ℕ) : ZMod p := ∑ k ∈ Finset.Ioo 0 q, ((k : ℕ) : ZMod p)⁻¹

/-- For every prime p > 5 there is a prime q ≤ (p+1)/2 with H(q-1) a primitive
root modulo p. -/
theorem main :
    ∀ p : ℕ, p.Prime → 5 < p →
      ∃ q : ℕ, q.Prime ∧ q ≤ (p + 1) / 2 ∧ IsPrimitiveRoot (harmonicMod p q) (p - 1) := by
  sorry

end OMA.S_oeis_a242222
