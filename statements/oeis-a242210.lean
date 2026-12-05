import Mathlib

/-!
# OEIS A242210: Bernoulli numbers as primitive roots

Source: https://oeis.org/A242210 (OEIS Foundation, CC BY-SA 4.0).

Entry: Number of primes p < prime(n) such that the Bernoulli number B_{p-1} is
a primitive root modulo prime(n).

Conjecture (Zhi-Wei Sun, May 07 2014), part (i): a(n) > 0 for all n > 2. In
other words, for any prime p > 3, there exists a prime q < p such that the
Bernoulli number B_{q-1} is a primitive root modulo p.

Formalization notes:
* We state the "in other words" form of part (i). (Part (ii), on Euler numbers,
  is a separate conjecture and is not included.)
* `bernoulli` is Mathlib's B_n with B_1 = -1/2 (only used for q = 2); this
  convention reproduces the entry's data.
* For a prime q < p the denominator of B_{q-1} is a product of primes r with
  r - 1 ∣ q - 1, all < p, so B_{q-1} reduces modulo p as numerator times the
  inverse of the denominator (`ratMod`).
* "Primitive root modulo p" is `IsPrimitiveRoot b (p - 1)` in `ZMod p`.
-/

namespace OMA.S_oeis_a242210

/-- The reduction of a rational number modulo p: numerator times the inverse of
the denominator in `ZMod p`. -/
def ratMod (p : ℕ) (x : ℚ) : ZMod p := (x.num : ZMod p) * ((x.den : ℕ) : ZMod p)⁻¹

/-- For every prime p > 3 there is a prime q < p with B_{q-1} a primitive root
modulo p. -/
theorem main :
    ∀ p : ℕ, p.Prime → 3 < p →
      ∃ q : ℕ, q.Prime ∧ q < p ∧ IsPrimitiveRoot (ratMod p (bernoulli (q - 1))) (p - 1) := by
  sorry

end OMA.S_oeis_a242210
