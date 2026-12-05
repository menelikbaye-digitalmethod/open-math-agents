import Mathlib

/-!
# A242747: Largest number k such that (k!+n!)/(k+n) is an integer.

Source: https://oeis.org/A242747
Credit: @xor2k

Derek Orr (May 21 2014), in the comments of A242747:
  For n > 2, the conjectured second-to-last value of k that makes (k!+n!)/(k+n) an integer is
  k = n!-n.

THE CLAIM IS FALSE (see the proof file, a disproof): for n = 8 the valid k end with
..., 13432, 20152, 40312, and 40312 = 8!-8 is the LAST valid k (it is a(8) in the DATA), so the
second-to-last valid k is 20152. The same happens for n = 9, 12, 16, 20.

Conventions:
* For fixed n, k is valid when (k!+n!)/(k+n) is an integer, i.e. (k + n) divides k! + n!
  (k + n > 0), with k ranging over the natural numbers (whether k = 0 is admitted does not
  matter: 0 is never valid for n > 2, and the claim only concerns the two largest valid k).
* The entry name says the valid k have a largest element a(n); the second-to-last valid k is
  the second largest one. The sentence is encoded as: n!-n is valid and there is exactly one
  valid k larger than n!-n. This is equivalent to the sentence (it forces the set of valid k
  to be finite, as the entry presupposes, and makes n!-n its second largest element).
* Left out, as separate sentences of the comment: the vague belief that there is a formula for
  the last value a(n) (not a precise statement); the claim that k+n is prime for n > 2 (with k
  the last value; Orr himself retracts it in the comment of Sep 26 2014, and it fails at n = 8,
  where 40312 + 8 = 8! is not prime); the conjecture that the smallest prime factor of
  k!/n!+1 is k+n (a separate conjecture).

Numerical check: a C brute force over all k (up to 20000 for n = 2..6, 130000 for n = 7,
60000 for n = 8) gives the largest valid k: 2, 8, 25, 2874, 12337, 125124, 40312 for
n = 2..8, and second-to-last valid k 3, 20, 115, 714, 5033 = n!-n for n = 3..7, but 20152
for n = 8. Using the (proved, Wilson) reduction that a valid k with k+n > max(n!, 2n) has
k+n prime dividing n!*(n-1)!+(-1)^n, a Python program reproduces the DATA: compared with DATA,
identical for all 19 terms n = 2..20. The sequence a itself is not needed for the claim and is
not defined here.
-/

namespace OMA.S_oeis_a242747

open Nat

/-- k is valid for n when (k!+n!)/(k+n) is an integer. -/
def Valid (n k : ℕ) : Prop := (k + n) ∣ k ! + n !

/-- Orr's conjecture: for n > 2 the second-to-last valid k is n!-n, i.e. n!-n is valid and
exactly one valid k exceeds it. -/
theorem main : ∀ n : ℕ, 2 < n → Valid n ((n !) - n) ∧ ∃! k : ℕ, (n !) - n < k ∧ Valid n k := by
  sorry

end OMA.S_oeis_a242747
