import Mathlib

/-!
# The first values of k for which (k!)² + 1 is prime

Title of the post: 'Sequences with high densities of primes: how to boost them to get even more and larger
primes'.

Source: https://mathoverflow.net/questions/374305

The posing sentences, quoted from the post (TeX as posted):

'For instance, the new following sequence is based on this principle, using $x=k!$ : $$g_k = (k!)^2 +1.$$ It has
less prime power than the sequence $k! +1$ , but this is compensated by the fact that the primes it generates
become very quickly extremely large. Still, $g_k$ is prime for $$k=1, 2, 3, 4, 5, 9, 10, 11, 13, 24,\cdots$$ and
maybe for some or all of $k=41, 55, 61, 73, 75, 80, 89$ .'

Reading choices.
* The list is read as the list, in increasing order, of all positive k (up to the post's search range) for
  which g_k is prime; in particular g_6, g_7 and g_8 are not prime.
* Formalized: the initial segment of that claim, 1 ≤ k ≤ 8: g_k is prime exactly when k ≤ 5. The later values
  k = 9, 10, 11, 13, 24 (primes with 12 to 48 digits), the list of candidates 41, ..., 89, and the post's general
  method and questions are not formalized.

When this statement was written the page had no answers.
-/

namespace OMA.S_mo_374305

theorem main : ∀ k : ℕ, 1 ≤ k → k ≤ 8 → (Nat.Prime ((Nat.factorial k) ^ 2 + 1) ↔ k ≤ 5) := by
  sorry

end OMA.S_mo_374305
