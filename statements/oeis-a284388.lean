import Mathlib

/-!
# A284388: 0-limiting word of the morphism 0 -> 1, 1 -> 001.

Source: https://oeis.org/A284388
Credit: @ceejcake

Entry A284388 (Clark Kimberling, offset 1). Data 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0,
1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, ...

The conjectures in the comments of the entry:
* Conjecture: the limiting frequency of 0's in both limiting words is 1/2.
* Conjecture: after the first term, same as one less than the run-lengths of the Thue-Morse
  sequence A010060. (George Beck)
* From Adnan Baysal, Aug 06 2023: Conjecture: Excluding the first two terms, if runs of 1s of
  length one are replaced by 0, and runs of 1s of length three are replaced by 1, we get the same
  sequence.
* (Adnan Baysal, Aug 06 2023) Conjecture: Index distance between two consecutive 1s is either one
  or three. Excluding the first two terms, if distances of one are replaced by 0, and distances of
  three are replaced by 1, we get the same sequence.

Only the last conjecture, Baysal's conjecture on index distances (both of its sentences), is
formalized here, completely. Not stated here: the frequency conjecture (it is the statement of
A284391, for both limiting words), Beck's Thue-Morse conjecture, and Baysal's separate conjecture
on runs of 1s (on the data, the coded runs of 1s give the sequence from its second term on).

Formalization notes:
* `sub` is the morphism on letters (every letter other than 0 goes to 001; only 0 and 1 occur),
  and `iter k` is the k-th iterate of the morphism applied to the word 0, as in the entry and its
  Mathematica program (Nest from {0}): 0, 1, 001, 11001, 00100111001, ... The even iterates begin
  with 0 and each is an initial segment of the next even one (iter 2 = 001 begins with 0); they
  converge to the 0-limiting word. Same conventions as the statement of A284391.
* `a n` (n ≥ 1) is letter n, counting from 1, of the 0-limiting word, read off iterate 2n, which
  has at least n letters; any later even iterate gives the same letter. `a 0 = 0` is not used.
* `onePos m` (m ≥ 1) is the index of the m-th 1 of the sequence: `Nat.nth` of the set of indices
  i ≥ 1 with a(i) = 1, at m - 1. So onePos 1 = 3, onePos 2 = 6, onePos 3 = 7, onePos 4 = 8.
  Two consecutive 1s are the m-th and the (m+1)-th, and their index distance is
  onePos (m + 1) - onePos m.
* Excluding the first two terms, the sequence is a(3), a(4), a(5), ..., whose m-th term is
  a(m + 2). The conjecture says: for every m ≥ 1, the m-th distance is 1 and a(m + 2) = 0, or the
  m-th distance is 3 and a(m + 2) = 1. This contains the first sentence (every distance is one or
  three) and the second (the distances, coded 1 -> 0 and 3 -> 1, give the sequence without its
  first two terms).
* Numerical check (Python copy of the definitions): a(1..86) is the data of the entry, and the
  statement holds for all m with onePos (m + 1) below 2.7 * 10^6.
-/

namespace OMA.S_oeis_a284388

/-- The morphism 0 -> 1, 1 -> 001 on letters. -/
def sub : ℕ → List ℕ
  | 0 => [1]
  | _ => [0, 0, 1]

/-- The k-th iterate of the morphism, starting with the word 0. -/
def iter : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => (iter k).flatMap sub

/-- A284388 (offset 1): the n-th letter of the 0-limiting word, read off the even iterate 2n. -/
def a (n : ℕ) : ℕ := (iter (2 * n)).getD (n - 1) 0

/-- The index of the m-th 1 (m ≥ 1) of the sequence. -/
noncomputable def onePos (m : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ a i = 1) (m - 1)

/-- Baysal's conjecture: the index distance between two consecutive 1s is one or three, and
replacing distances one by 0 and three by 1 gives the sequence without its first two terms. -/
theorem main : ∀ m : ℕ, 1 ≤ m →
    (onePos (m + 1) - onePos m = 1 ∧ a (m + 2) = 0) ∨
    (onePos (m + 1) - onePos m = 3 ∧ a (m + 2) = 1) := by
  sorry

end OMA.S_oeis_a284388
