import Mathlib

/-!
# A225767: Least k>0 such that k^5+n is prime, or 0 if k^5+n is never prime.

Source: https://oeis.org/A225767
Credit: @CrimsonSithria

NAME: Least k>0 such that k^5+n is prime, or 0 if k^5+n is never prime. Offset 0.
Data: 0, 1, 1, 8, 1, 2, 1, 4, 3, 2, 1, 2, 1, 6, 3, 2, 1, 6, 1, 10, 3, 2, 1, 14, 7, ...

The conjecture stated here is the second sentence of the comment of Robert Israel, Apr 25 2016:
  If x^5 + n is irreducible, the Bunyakovsky conjecture implies a(n) is finite.
So: for every n such that x^5 + n is irreducible, some k > 0 makes k^5 + n prime, i.e. a(n) is
given by the least such k rather than by the fallback value 0.

This is the instance f = x^5 + n of the Bunyakovsky conjecture, which is open for every polynomial
of degree at least 2. Its other hypotheses hold automatically: x^5 + n is monic, its leading
coefficient is positive, and its values at 0 and 1 are the coprime integers n and n + 1, so no
prime divides every value.

Translation choices:
* n ranges over all natural numbers, as the offset of the entry is 0, and k over the positive
  naturals, as in the NAME.
* Irreducible means irreducible in ℚ[x]. For the monic polynomial x^5 + n this is the same as
  irreducibility in ℤ[x] (Gauss's lemma).
* The first sentence of the comment, the Brillhart-Filaseta-Odlyzko consequence that
  a(n) > n > 1 forces x^5 + n to be irreducible, is a theorem and is not part of the conjecture.

Data check: for n = 0..99, x^5 + n is reducible exactly for n = 0, 1, 32 (the fifth powers), and
the DATA has a(n) > 0 at every other n, as the statement predicts. The DATA also shows that the
implication cannot be reversed: a(1) = 1, since 1^5 + 1 = 2 is prime, although x^5 + 1 factors.
-/

namespace OMA.S_oeis_a225767

open Polynomial

theorem main :
    ∀ n : ℕ, Irreducible (X ^ 5 + C (n : ℚ)) → ∃ k : ℕ, 0 < k ∧ (k ^ 5 + n).Prime := by
  sorry

end OMA.S_oeis_a225767
