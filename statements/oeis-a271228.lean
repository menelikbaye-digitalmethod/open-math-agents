import Mathlib

/-!
# A271228: p-defects of y^2 = x^3 + 17 at primes p == 1 (mod 3)
Source: https://oeis.org/A271228

A271228(n) = p - N(p), where p = prime(n) and N(p) is the number of solutions (x, y)
modulo p of the congruence y^2 == x^3 + 17 (mod p) (affine solutions only, A271227).

The precise claim formalized is Conjecture [WL] of the entry: for a prime p == 1 (mod 3),
written as p = A^2 + 3 B^2 (A = A001479(m+1), B = A001480(m+1) for p = A002476(m)), one has
a(n) = + or - sqrt(4 p - 3 q^2) where q^2 is one of (2 B)^2, (A - B)^2, (A + B)^2.

Formalization choices:
* The OEIS text has a misplaced parenthesis, sqrt(4*prime(n)) - 3*q(m)^2); the intended
  reading (confirmed on the data, e.g. p = 7: A = 2, B = 1, a = -5 = -sqrt(28 - 3)) is
  sqrt(4 p - 3 q^2). The claim a = + or - sqrt(V) with V a real number is stated as
  a^2 = V, which forces V >= 0, so it is equivalent.
* N(p) counts pairs (x, y) with 0 <= x, y < p and y^2 mod p = (x^3 + 17) mod p, i.e. the
  points of the affine curve over ZMod p; this matches the data (a(4) = -5 for p = 7,
  a(25) = -5 for p = 97, a(29) = -2 for p = 109, a(18) = 13 for p = 61).
* A002476 is the list of primes == 1 (mod 3) (equivalently == 1 (mod 6)); p = 3 (the first
  entry of A001479/A001480) is excluded by the offset m+1, matching p % 3 = 1 here.
* A001479/A001480 give the unique pair of nonnegative integers (A, B) with
  p = A^2 + 3 B^2 (for p == 1 (mod 3) this pair exists and is unique, and B > 0). The
  statement quantifies over all natural A, B with p = A^2 + 3 B^2, which by uniqueness is
  the same as using those sequences; the hypothesis is never vacuous.
* The three alternatives are q = 2 B, q = A - B, q = A + B (as integers; only q^2 matters).
* Sanity check: verified in Python for all 384 primes p == 1 (mod 3) with 7 <= p < 6000.
  This is expected to be true (it follows from the classical evaluation of the trace of
  Frobenius of the CM curve y^2 = x^3 + D via sextic residue symbols), but the entry
  records it as a conjecture.
-/

namespace OMA.S_oeis_a271228

/-- Number of pairs `(x, y)` with `0 ≤ x, y < p` and `y ^ 2 ≡ x ^ 3 + 17 (mod p)`. -/
def numSol (p : ℕ) : ℕ :=
  ((Finset.range p ×ˢ Finset.range p).filter
    (fun xy : ℕ × ℕ => xy.2 ^ 2 % p = (xy.1 ^ 3 + 17) % p)).card

theorem main :
    ∀ p : ℕ, p.Prime → p % 3 = 1 → ∀ A B : ℕ, p = A ^ 2 + 3 * B ^ 2 →
      ∃ q : ℤ, (q = 2 * (B : ℤ) ∨ q = (A : ℤ) - B ∨ q = (A : ℤ) + B) ∧
        ((p : ℤ) - (numSol p : ℤ)) ^ 2 = 4 * (p : ℤ) - 3 * q ^ 2 := by
  sorry

end OMA.S_oeis_a271228
