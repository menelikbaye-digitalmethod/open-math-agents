import Mathlib

/-!
# A005846: Primes of the form k^2 + k + 41.

Source: https://oeis.org/A005846
Credit: @jagraj28

The source (comments of A005846). Luis Rodriguez, Jun 22 2008, quotes the claim: It is possible
to find a polynomial of the form n^2 + n + B that gives prime numbers for n = 0, ..., A, A being
any number. T. D. Noe, Aug 31 2009, answers: Contrary to the last comment, Mollin's Theorem 2.1
shows that any A is possible if the Prime k-tuples Conjecture is assumed.

Formalization choices.
1. The statement is the implication of the source: the prime k-tuples conjecture implies that
   for every A there is B with n^2 + n + B prime for all n = 0, ..., A.
2. Prime k-tuples conjecture, in its standard qualitative form (Hardy and Littlewood, Dickson):
   for every finite set H of natural numbers that is admissible, there are infinitely many n such
   that n + h is prime for every h in H.
3. Admissible: for every prime p the set H misses some residue class modulo p, written as: there
   is r with p not dividing r + h for every h in H (equivalently the classes of the h do not cover
   all of Z/pZ).
4. A, B and n are natural numbers (B must be at least 2 since n = 0 gives B itself); any A is
   possible is read as: for every A there exists such a B (B = 41 gives A = 39).
-/

namespace OMA.S_oeis_a005846

/-- A finite set `H` of shifts is admissible: for every prime `p` some residue class `r` modulo
`p` avoids `-h` for all `h ∈ H`. -/
def Admissible (H : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ h ∈ H, ¬ p ∣ r + h

/-- The prime k-tuples conjecture (qualitative form): every admissible finite set of shifts `H`
has infinitely many `n` with `n + h` prime for all `h ∈ H`. -/
def PrimeKTuplesConjecture : Prop :=
  ∀ H : Finset ℕ, Admissible H → Set.Infinite {n : ℕ | ∀ h ∈ H, (n + h).Prime}

/-- Mollin's Theorem 2.1 as quoted by T. D. Noe (Aug 31 2009): under the prime k-tuples
conjecture, for every `A` some `n ^ 2 + n + B` is prime for all `n = 0, ..., A`. -/
theorem main :
    PrimeKTuplesConjecture → ∀ A : ℕ, ∃ B : ℕ, ∀ n ≤ A, (n ^ 2 + n + B).Prime := by
  sorry

end OMA.S_oeis_a005846
