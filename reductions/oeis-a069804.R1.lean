import OMAStatements.S_oeis_a069804
import Mathlib

/-! # Reduction oeis-a069804.R1 - consecutive palindromic-prime pairs, two inclusions

The conjecture: the set of larger members of consecutive primes that are both
decimal palindromes is exactly `{3, 5, 7, 11, 191, 797, 929}` ("conjectured to
be complete"). A set equality is two inclusions:

* `H1` : each of the seven listed terms qualifies - a finite verification per
  term (palindrome, primality, and absence of primes strictly between it and
  its palindromic predecessor are all certifiable).
* `H2` : every qualifying term is listed - the open completeness half: no
  further consecutive palindromic-prime pair exists. -/

namespace OMA.R_oeis_a069804_R1

/-- Membership direction: the seven listed terms satisfy the defining property. -/
def H1 : Prop :=
  ({3, 5, 7, 11, 191, 797, 929} : Set ℕ) ⊆
    {q : ℕ | OMA.S_oeis_a069804.IsPalindrome q ∧
      ∃ p : ℕ, p.Prime ∧ OMA.S_oeis_a069804.IsPalindrome p ∧
        OMA.S_oeis_a069804.IsNextPrime p q}

/-- Completeness direction: the listed terms exhaust the set. -/
def H2 : Prop :=
  {q : ℕ | OMA.S_oeis_a069804.IsPalindrome q ∧
      ∃ p : ℕ, p.Prime ∧ OMA.S_oeis_a069804.IsPalindrome p ∧
        OMA.S_oeis_a069804.IsNextPrime p q} ⊆
    ({3, 5, 7, 11, 191, 797, 929} : Set ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069804.main := by
  intro h1 h2
  exact le_antisymm h2 h1

end OMA.R_oeis_a069804_R1
