import Mathlib

/-!
# A109860: Triangle whose n-th row contains the next n numbers relatively prime to n! and not occurring in a previous row. a(1) = 1.

Source: https://oeis.org/A109860
Credit: @xor2k

Comment section of A109860 (unsigned; the entry is by Amarnath Murthy, Jul 08 2005, corrected,
extended and edited by Franklin T. Adams-Watters, Apr 14 2006):

  2 is the only prime that is not a member. Conjecture: There are finitely many composite terms.

The statement below is the conjecture sentence, `There are finitely many composite terms`, as
written. THIS CONJECTURE IS FALSE; the target is `OMA.disproof`. Every square p^2 of a prime
p >= 5 is a term (25 in row 4, 49 in row 6, 121, 169, ...), so there are infinitely many
composite terms. Reason: from row 3 on all terms are coprime to 6, so the j-th term (from 0) of
row n is at least 3*j above the last term of row n-1; hence the last term L(n) of row n satisfies
L(n) >= L(n-1) + 3*(n-1) for n >= 3, so 2*L(n) + 6 >= 3*n*(n-1) and L(n) >= (n+1)^2 for n >= 8.
For a prime p >= 11 the value p^2 is therefore reached in a row n <= p-1, where p^2 is coprime
to n!, and a row contains every number coprime to n! between the last term of the previous row
and its own last term. The entry itself carries the later comment of Franklin T. Adams-Watters
(Apr 14 2006), `The sequence contains infinitely many composites` (with a heuristic reason).
The statement is kept as the entry has it, so that it can be refuted; it is not weakened or
repaired.

Conventions:
* Rows are numbered n = 1, 2, 3, ... and row n has n terms, as in the triangle displayed in the
  entry (1 / 3 5 / 7 11 13 / 17 19 23 25 / ...). `T n j` is the term at position j of row n,
  positions counted from 0 (0 <= j < n). Row n consists of the n smallest numbers that are
  greater than the last term `T (n-1) (n-2)` of row n-1 and coprime to n!; row 1 consists of the
  smallest positive integer, 1 (the `a(1) = 1` of the name). In Lean, `T 0 j = 0` stands for the
  empty start, and `T (n+1) j` is `Nat.nth` (the j-th element, counted from 0, in increasing
  order) of the numbers m with `T n (n-1) < m` and m coprime to (n+1)!; for n = 0 the bound is
  `T 0 0 = 0`, for n >= 1 it is the last term of row n.
* Reading of `next ... and not occurring in a previous row`: the rows are increasing and each
  row starts above the end of the previous one (so nothing of a previous row can occur again).
  The other possible reading, `the n smallest positive integers coprime to n! that do not occur
  in a previous row`, defines the same triangle: a number below the end of row n-1 that was
  not used was passed over in some row k < n because it is not coprime to k!, and then it is
  not coprime to n! either. Both readings were computed (python): they agree with each other on
  rows 1..120 and both reproduce the DATA, so the DATA does not separate them and the disproof
  applies to both.
* `IsTerm m`: m occurs in the triangle, m = T n j for some n >= 1 and 0 <= j < n. A composite
  term is a term m with 1 < m that is not prime. `main` says that the set of composite terms is
  finite. The flat numbering of the terms (the entry has offset 0 while its name says a(1) = 1)
  plays no role for this claim.
* The first sentence of the comment, `2 is the only prime that is not a member`, is stated in
  the entry as a fact before the word `Conjecture` and is not part of the conjecture; it is
  left out of `main` (it happens to be true: every odd prime p is reached in a row n < p). Adding
  it would change what has to be refuted, the conjecture sentence alone.

Numerical check: a Python copy of the definition gives the rows
1 / 3, 5 / 7, 11, 13 / 17, 19, 23, 25 / 29, 31, 37, 41, 43 / 47, 49, 53, 59, 61, 67 /
71, 73, 79, 83, 89, 97, 101 / ...; compared with DATA: identical for all 60 terms of the entry.
In addition the values of rows 1..6 (the first 21 terms, 1, 3, 5, 7, 11, 13, 17, 19, 23, 25, 29,
31, 37, 41, 43, 47, 49, 53, 59, 61, 67) were proved in Lean from the definition `T` below (scratch
file, `Nat.nth_count` and `decide`), so the Lean definition itself, not only the Python copy,
gives the DATA there.
Rows 1..139 (9730 terms) contain 1818 composite terms, the first being 25, 49, 121, 143, 169,
187, 209, 221, 247, 289, 299, 323; every p^2 with p prime, 5 <= p <= 659, is a term of rows
1..300.
-/

namespace OMA.S_oeis_a109860

/-- The triangle A109860: `T n j` is the term at position j (counted from 0, 0 ≤ j < n) of row n
(n ≥ 1). Row n + 1 lists, in increasing order, the smallest numbers m greater than the last term
`T n (n - 1)` of row n (greater than `T 0 0 = 0` for the first row) that are coprime to (n + 1)!. -/
noncomputable def T : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, j => Nat.nth (fun m => T n (n - 1) < m ∧ Nat.Coprime m (n + 1).factorial) j

/-- m is a term of the triangle: it stands at one of the n positions of some row n ≥ 1. -/
def IsTerm (m : ℕ) : Prop := ∃ n j : ℕ, 1 ≤ n ∧ j < n ∧ T n j = m

/-- The conjecture of the entry (false, see the header): there are finitely many composite
terms. -/
theorem main : Set.Finite {m : ℕ | IsTerm m ∧ 1 < m ∧ ¬ m.Prime} := by
  sorry

end OMA.S_oeis_a109860
