import Mathlib

/-!
# A355148: Numbers that are the concatenation of two palindromes and that have exactly two palindromic factors, all with the same number of d

Source: https://oeis.org/A355148
Credit: @jagraj28

The sequence: numbers with 2d decimal digits whose first d digits and last d digits are
both d-digit palindromes, and which are a product of two d-digit palindromes.

Source sentence (comment by Chai Wah Wu, Aug 23 2022, on A355148 by Nicolas Belohoubek):
Terms with 2 decompositions: 12 = 3*4 = 2*6, 16 = 4*4 = 2*8, 18 = 2*9 = 3*6, 24 = 4*6 = 3*8,
36 = 4*9 = 6*6, 153535351846464648 = 189828981*808808808 = 172727271*888888888, ...
Conjecture: these are an infinite number of such terms.

Interpretation choices:
* A d-digit palindrome is a natural number whose base-10 digit list has length d (so no
  leading zero) and equals its reverse.
* N is a term (for its digit length 2d, d >= 1) when the first d digits, N / 10^d, and the
  last d digits, N % 10^d, are both d-digit palindromes; the last block may not start with 0,
  as in the example 131080 = 232*565, which is not a term because 080 begins with 0.
* A decomposition of N is an unordered pair p <= q of d-digit palindromes with p * q = N
  (so 12 = 3*4 = 2*6 has 2 and 16 = 4*4 = 2*8 has 2, the square counted once).
* Terms with 2 decompositions is read as exactly 2, since the comment lists the term
  113131311886868688 with 3 decompositions separately.
* The conjecture is that the set of terms with exactly 2 decompositions is infinite.
-/

namespace OMA.S_oeis_a355148

/-- `m` is a `d`-digit decimal palindrome (no leading zero). -/
abbrev IsDPal (d m : ℕ) : Prop :=
  (Nat.digits 10 m).length = d ∧ (Nat.digits 10 m).reverse = Nat.digits 10 m

/-- Unordered decompositions `N = p * q`, `p ≤ q`, into two `d`-digit palindromes. -/
def decomps (d N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc (10 ^ (d - 1)) (10 ^ d - 1)) ×ˢ (Finset.Icc (10 ^ (d - 1)) (10 ^ d - 1))).filter
    (fun pq => pq.1 ≤ pq.2 ∧ IsDPal d pq.1 ∧ IsDPal d pq.2 ∧ pq.1 * pq.2 = N)

/-- `N` has `2d` digits and is the concatenation of two `d`-digit palindromes. -/
abbrev IsConcat (d N : ℕ) : Prop :=
  1 ≤ d ∧ (Nat.digits 10 N).length = 2 * d ∧ IsDPal d (N / 10 ^ d) ∧ IsDPal d (N % 10 ^ d)

/-- There are infinitely many terms of A355148 with exactly two decompositions. -/
theorem main : Set.Infinite {N : ℕ | ∃ d : ℕ, IsConcat d N ∧ (decomps d N).card = 2} := by
  sorry

end OMA.S_oeis_a355148
