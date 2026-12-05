import Mathlib

/-!
# The factorization 196883 = 47 · 59 · 71

Title of the post: 'The largest primes in the monster group construction'.

The posing sentences, quoted from the post (TeX as posted):

'The Monster fixes (vectorwise) a 1-space in this algebra and acts absolutely irreducibly on the
196883-dimensional orthogonal complement of this 1-space (https://en.wikipedia.org/wiki/Griess_algebra).
The factorization of 196883 is 47*59*71. Is this concidence or can it be understood from the construction of
the group?'

Reading choices.
* 'The factorization of 196883 is 47*59*71' is read as: 196883 = 47 · 59 · 71 with 47, 59 and 71 prime, so
  the prime factorization of 196883, listed in increasing order, is [47, 59, 71].
* The statements about the Monster group and the Griess algebra, and the question whether the coincidence
  has an explanation, are not formalized.

Formalized here: the factorization claim.

Source: https://mathoverflow.net/questions/244450
-/

namespace OMA.S_mo_244450

theorem main : 196883 = 47 * 59 * 71 ∧ Nat.Prime 47 ∧ Nat.Prime 59 ∧ Nat.Prime 71 ∧
    Nat.primeFactorsList 196883 = [47, 59, 71] := by
  sorry

end OMA.S_mo_244450
