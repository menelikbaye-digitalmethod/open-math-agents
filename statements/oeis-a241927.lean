import Mathlib

/-!
# A241927: Smallest k^2 >= 1 such that n - k^2 is a semiprime p*q in Fermi-Dirac arithmetic

Source: https://oeis.org/A241927 (Vladimir Shevelev, May 02 2014).

The terms of A050376 (the primes of Fermi-Dirac arithmetic) are the numbers p^(2^k) with p
prime and k >= 0. Comment in the entry: The conjecture that every even number >= 4 is a sum of
two A050376 terms is a weaker form of the Goldbach conjecture; as such, it is natural to refer to
it as a Goldbach conjecture in Fermi-Dirac arithmetic (FDGC). (The entry also proves that FDGC is
equivalent to a(m^2) differing from 2 for all m.)

Formalization. FDGC: every even natural number n >= 4 is the sum of two (not necessarily
distinct) terms of A050376.
-/

namespace OMA.S_oeis_a241927

/-- Terms of A050376: numbers of the form p^(2^k) with p prime and k >= 0. -/
def IsFermiDiracPrime (m : ℕ) : Prop := ∃ p k : ℕ, p.Prime ∧ m = p ^ (2 ^ k)

theorem main :
    ∀ n : ℕ, Even n → 4 ≤ n → ∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a + b := by
  sorry

end OMA.S_oeis_a241927
