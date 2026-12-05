import Mathlib

/-!
# A118286: Numbers n such that n == 0 (mod 4) or n == 2 (mod 12).

Source: https://oeis.org/A118286
Credit: @sebastiantecsi

The comments of A118286 carry one conjecture (T. D. Noe, Apr 23 2006):

*Except for n=2, conjectured n such that A118278(n)=-1 and A118282(n)=-1; n such that there is an
infinite set of numbers not representable as the sum of three n-gonal numbers or three generalized
n-gonal numbers.*

A118278 (https://oeis.org/A118278, offset 3) is the *conjectured largest number that is not the sum
of three n-gonal numbers, or -1 if there is no largest number*. A118282 (https://oeis.org/A118282,
offset 3) is the same for three *generalized* n-gonal numbers.

`main` states: for every n >= 3, n is a term of A118286 if and only if A118278(n) = -1 and
A118282(n) = -1, that is, if and only if infinitely many numbers are not sums of three n-gonal
numbers and infinitely many numbers are not sums of three generalized n-gonal numbers.

Conventions and readings:
* The k-th n-gonal number is ((n - 2) k^2 - (n - 4) k) / 2 (the MathWorld page linked from A118278).
  The division is exact, since (n - 2) k^2 - (n - 4) k = (n - 2) k (k - 1) + 2 k. Ordinary n-gonal
  numbers take k >= 0; generalized n-gonal numbers take every integer k (A001318, A085787, A001082
  and A118277, cited by A118282, list the generalized pentagonal, heptagonal, octagonal and 9-gonal
  numbers this way).
* The value at k = 0 is 0, as in the OEIS polygonal sequences (A000217, A000290, A000326, ...).
  A118278 and A118282 use this: both have a(3) = 0 *because every number can be written as the sum
  of three triangular numbers*, which needs 0 as a triangular number.
* *Numbers* are the nonnegative integers, the domain of these OEIS sequences.
* The value -1 means that there is no largest number that is not representable. The value 0 is used
  when every number is representable (a(3) = 0 above), so -1 marks the case where the set of
  non-representable numbers is unbounded. For a set of natural numbers that is the same as being
  infinite, which is also the wording of the second half of the comment; it is stated with
  `Set.Infinite`.
* *Except for n=2*: polygonal numbers are taken for n >= 3, the offset of A118278 and A118282, so the
  term 2 of A118286 is left out by the hypothesis 3 <= n.
* The second half of the comment, after the semicolon, restates the first: A118278(n) = -1 is the
  infinitude for three n-gonal numbers and A118282(n) = -1 the infinitude for three generalized
  n-gonal numbers. The conjunction is kept as the source writes it, even though every sum of three
  n-gonal numbers is also a sum of three generalized ones, so the second conjunct implies the first.
* Membership in A118286 is its name: n % 4 = 0 or n % 12 = 2.

Status: Haensch and Kane (Almost universal ternary sums of polygonal numbers, Research in Number
Theory 4 (2018), arXiv:1607.06573) show that three generalized m-gonal numbers represent every
sufficiently large integer when m is not 2 mod 3 and 4 does not divide m. That covers part of one
direction for the generalized numbers only (m = 5 and m = 11 mod 12 are not covered).
-/

namespace OMA.S_oeis_a118286

/-- The `k`-th `n`-gonal number `((n - 2) k ^ 2 - (n - 4) k) / 2`, for an integer index `k`
(the division by 2 is exact). -/
def polygonal (n : ℕ) (k : ℤ) : ℤ :=
  (((n : ℤ) - 2) * k ^ 2 - ((n : ℤ) - 4) * k) / 2

/-- `m` is the sum of three `n`-gonal numbers (indices `k ≥ 0`, so `0` is allowed). -/
def IsSumThreePolygonal (n m : ℕ) : Prop :=
  ∃ a b c : ℕ, (m : ℤ) = polygonal n a + polygonal n b + polygonal n c

/-- `m` is the sum of three generalized `n`-gonal numbers (indices `k ∈ ℤ`). -/
def IsSumThreeGenPolygonal (n m : ℕ) : Prop :=
  ∃ a b c : ℤ, (m : ℤ) = polygonal n a + polygonal n b + polygonal n c

/-- `A118278(n) = -1`: there is no largest number that is not the sum of three `n`-gonal numbers,
i.e. infinitely many numbers are not such a sum. -/
def A118278EqNegOne (n : ℕ) : Prop :=
  {m : ℕ | ¬ IsSumThreePolygonal n m}.Infinite

/-- `A118282(n) = -1`: there is no largest number that is not the sum of three generalized
`n`-gonal numbers, i.e. infinitely many numbers are not such a sum. -/
def A118282EqNegOne (n : ℕ) : Prop :=
  {m : ℕ | ¬ IsSumThreeGenPolygonal n m}.Infinite

/-- `n` is a term of A118286: `n ≡ 0 (mod 4)` or `n ≡ 2 (mod 12)`. -/
def InA118286 (n : ℕ) : Prop :=
  n % 4 = 0 ∨ n % 12 = 2

theorem main :
    ∀ n : ℕ, 3 ≤ n → (InA118286 n ↔ A118278EqNegOne n ∧ A118282EqNegOne n) := by
  sorry

end OMA.S_oeis_a118286
