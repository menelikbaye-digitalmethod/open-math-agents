import Mathlib

/-!
# A230667: Smallest starting number for n consecutive odd numbers that are primes or pseudoprime (base 2).

Source: https://oeis.org/A230667
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A230667 (Shyam Sunder Gupta, Oct 27 2013), second
sentence of the comment: It is conjectured that the sequence is full, that is, a(6) does not
exist.

Conventions:
* The sequence has offset 1 (data 3, 3, 3, 641, 280743771536011781, ...).
* An odd number m is a prime or a base-2 (Fermat) pseudoprime exactly when m is prime or m > 1 and
  2^(m-1) == 1 (mod m) (a base-2 pseudoprime is a composite m with this congruence); this is the
  predicate `Good`. a(6) does not exist says that there are no six consecutive odd numbers m, m+2,
  ..., m+10 all of which are Good.
-/

namespace OMA.S_oeis_a230667

/-- m is a prime or a base-2 Fermat pseudoprime. -/
def Good (m : ℕ) : Prop := m.Prime ∨ (1 < m ∧ 2 ^ (m - 1) % m = 1)

/-- The conjecture recorded in A230667. -/
theorem main : ¬ ∃ m : ℕ, Odd m ∧ ∀ i : ℕ, i < 6 → Good (m + 2 * i) := by
  sorry

end OMA.S_oeis_a230667
