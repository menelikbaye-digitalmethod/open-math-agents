import Mathlib

/-!
# A279392: sign of the p-defect of y^2 = x^3 + 4x for part I primes p == 1 (mod 4)
Source: https://oeis.org/A279392 (with https://oeis.org/A278720)

A279392 lists the primes p == 1 (mod 4) with p = A^2 + B^2, A odd, B even
(A = A002972(m), B = 2 A002973(m)), for which A + B == 1 (mod 4) ('part I').
The entry says that for the p-defects d(p) = p - N(p) of the congruence
y^2 == x^3 + 4 x (mod p) (A278720), 'for nonvanishing entries the sign is conjectured to be
+ for these part I primes'.

What is formalized: for every prime p == 1 (mod 4) and natural numbers A, B with
p = A^2 + B^2, A odd, B even and (A + B) % 4 = 1, if d(p) is nonzero then d(p) > 0.

Formalization choices:
* N(p) counts pairs (x, y) with 0 <= x, y < p and y^2 mod p = (x^3 + 4 x) mod p (affine
  solutions mod p, A276730). This reproduces the A278720 data: for the first primes
  2, 3, 5, 7, 11, 13, 17, ... the defects are 0, 0, -2, 0, 0, 6, 2, ... (checked in Python).
* A002972/A002973 give the unique nonnegative A (odd) and B/2 with p = A^2 + B^2; such a
  pair exists and is unique for p == 1 (mod 4), so quantifying over all natural A, B with
  these properties is the same as using those sequences, and is never vacuous.
* The qualifier 'for nonvanishing entries' is kept as the hypothesis d(p) /= 0.
* Only the part I claim (sign +) is formalized, since that is the claim about the primes of
  this sequence; the companion claim (sign - for part II, A + B == 3 (mod 4)) belongs to
  A279393 and is left out.
* Sanity check: verified in Python for all 383 primes p == 1 (mod 4) below 6000 (both
  parts). The claim is expected to be true (Martin-Ono formula for the weight 2 newform of
  level 32), but the entry records it as a conjecture.
-/

namespace OMA.S_oeis_a279392

/-- Number of pairs `(x, y)` with `0 ≤ x, y < p` and `y ^ 2 ≡ x ^ 3 + 4 x (mod p)`. -/
def numSol (p : ℕ) : ℕ :=
  ((Finset.range p ×ˢ Finset.range p).filter
    (fun xy : ℕ × ℕ => xy.2 ^ 2 % p = (xy.1 ^ 3 + 4 * xy.1) % p)).card

theorem main :
    ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ A B : ℕ, p = A ^ 2 + B ^ 2 → A % 2 = 1 → B % 2 = 0 →
      (A + B) % 4 = 1 → (p : ℤ) - (numSol p : ℤ) ≠ 0 → 0 < (p : ℤ) - (numSol p : ℤ) := by
  sorry

end OMA.S_oeis_a279392
