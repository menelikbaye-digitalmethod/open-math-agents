import Mathlib

/-!
# A256370: Positive integers n such that n^4 + (n+1)^4 + (n+2)^4 + (n+3)^4 + (n+4)^4 is prime.

Source: https://oeis.org/A256370
Credit: @xor2k

Robert Israel (Mar 29 2015), in the comment section of A256370:
  All terms == 1 (mod 6). Bunyakovsky's conjecture implies that the sequence is infinite.

Only the first sentence, All terms == 1 (mod 6), is formalized. The second sentence is a
conditional statement whose hypothesis (Bunyakovsky's conjecture) is an open problem; it is left
out.

Conventions:
* The sequence is a list of numbers with a property (offset 1 only numbers the terms), so it is
  given as the set `S` of its terms: the positive integers n (n ≥ 1, as in the name) such that
  `f n = n^4 + (n+1)^4 + (n+2)^4 + (n+3)^4 + (n+4)^4` is prime. The claim on all terms is a claim
  on all elements of `S`; the index of a term plays no role.
* == 1 (mod 6) is `n % 6 = 1` on ℕ.

Numerical check: a Python copy of the definition gives 7, 25, 97, 115, 145, 169, 223, 247, 343,
379, 385, 421, 541, 577, 601, 607, 673, 691, 751, 847, ... for the elements of S in increasing
order; compared with DATA: identical for the first 48 terms (all terms of the entry). The claim
was checked for all n < 100000. (n = 0 gives f 0 = 354, not prime, so the restriction to positive
n does not change the set.)
-/

namespace OMA.S_oeis_a256370

/-- The sum of five consecutive fourth powers starting at n. -/
def f (n : ℕ) : ℕ := n ^ 4 + (n + 1) ^ 4 + (n + 2) ^ 4 + (n + 3) ^ 4 + (n + 4) ^ 4

/-- A256370 as a set: positive integers n such that f n is prime. -/
def S : Set ℕ := {n | 0 < n ∧ Nat.Prime (f n)}

/-- All terms are congruent to 1 modulo 6. -/
theorem main : ∀ n : ℕ, n ∈ S → n % 6 = 1 := by
  sorry

end OMA.S_oeis_a256370
