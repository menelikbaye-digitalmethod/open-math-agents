import Mathlib

/-!
# A384490: Prime numbers p such that both roots of x^2 - x - 1 modulo p are primitive roots modulo p.

Source: https://oeis.org/A384490
Credit: @xor2k

Michael Somos (Oct 01 2026), in the comments of A384490:
  Conjecture: these numbers are all in A106963.

Conventions:
* A106963 (Primes of the form 4x^2 + 5y^2): the primes n with n = 4 x^2 + 5 y^2 for some
  natural numbers x, y.
* A384490: p is a term iff p is prime, x^2 - x - 1 has two distinct roots in ZMod p, and every
  root r of x^2 - x - 1 in ZMod p is a primitive root modulo p, i.e. orderOf r = p - 1. Requiring
  two distinct roots excludes p = 5 (double root 3), as do the DATA and all programs of the entry
  (the Maple program requires two roots, the Mathematica program requires (5/p) = 1).
* The conjecture says every term of A384490 is a term of A106963; it is stated as an inclusion of
  sets (every p with the defining property lies in A106963), which does not depend on the number
  of terms.

Numerical check: a Python copy of the definition gives 41, 61, 109, 149, 241, 269, 389, 409, 449,
569, 601, 641, 701, 821, 929, 1129, 1181, 1201, 1301, 1321, ...; compared with DATA: identical for
all 46 terms of the entry. All terms below 30000 are of the form 4x^2 + 5y^2.
-/

namespace OMA.S_oeis_a384490

/-- A106963: primes of the form 4x^2 + 5y^2. -/
def InA106963 (n : ℕ) : Prop := n.Prime ∧ ∃ x y : ℕ, n = 4 * x ^ 2 + 5 * y ^ 2

/-- A384490: primes p such that x^2 - x - 1 has two roots modulo p and both roots are primitive
roots modulo p. -/
def IsTerm (p : ℕ) : Prop :=
  p.Prime ∧ (∃ r s : ZMod p, r ≠ s ∧ r ^ 2 - r - 1 = 0 ∧ s ^ 2 - s - 1 = 0) ∧
    ∀ r : ZMod p, r ^ 2 - r - 1 = 0 → orderOf r = p - 1

/-- Somos' conjecture: all terms of A384490 are in A106963. -/
theorem main : ∀ p : ℕ, IsTerm p → InA106963 p := by
  sorry

end OMA.S_oeis_a384490
