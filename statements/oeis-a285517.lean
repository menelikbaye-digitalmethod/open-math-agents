import Mathlib

/-!
# A285517: Positions of 1 in A285515; complement of A285516.

Source: https://oeis.org/A285517 (and https://oeis.org/A285515, https://oeis.org/A285501)
Credit: @xor2k

Clark Kimberling, in the comment section of A285517 (the entry is from Apr 30 2017):
  Conjecture: a(n)/n -> (1+sqrt(5))/2 = golden ratio (A001622).

This one-sentence conjecture is the only claim of the entry, and it is formalized completely.

Conventions:
* A285501 (offset 1) is the 0-limiting word of the morphism 0->11, 1->0011. `sub` is the
  morphism on letters and `iter k` is the k-th iterate applied to the seed word 0, as in the
  Mathematica program of the entries (Nest from {0}). The even iterates are prefixes of each
  other (iter 2 = 00110011 begins with 0); the 0-limiting word is their limit.
  Review flag (definition of the limit word): `b n` is the n-th letter of iterate 2n,
  `(iter (2 * n))[n - 1]`; this iterate has length at least n, and the n-th letter of iter (2k)
  does not depend on k for k ≥ n.
* A285515 (offset 1) is the {00->0, 11->1}-transform of A285501. `collapse` is the literal
  left-to-right replacement of the blocks 00 and 11 (as StringReplace in the Mathematica program
  of the entries; any other letter is kept). Review flag: `c n` is the n-th letter of the
  transform of the first 2n letters b 1, ..., b (2n) of A285501. A285501 is a concatenation of
  the aligned blocks 00 and 11, so the transform halves it, and the transform of the first 2n
  letters is the first n letters of the transform.
  The entry A285515 also says that the same word is the 0-limiting word of 0->11, 1->0101; this
  is not used as a definition.
* A285517 (offset 1): `a n` is the n-th position m ≥ 1 with c m = 1 in increasing order,
  `Nat.nth (fun m => 0 < m ∧ c m = 1) (n - 1)`. Junk values b 0 = c 0 = 0 are not used.

Numerical check: a Python copy of the definitions gives
b = 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, ...,
c = 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, ...,
a = 2, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 22, 24, 26, 28, 29, 30, 32, 34, ...
(compared with DATA of A285501, A285515, A285517: identical for all 86, 86, 65 terms; the
positions of 0 agree with all 60 terms of A285516). a(n)/n - (1+sqrt 5)/2 is about 4.6e-7 at
n = 3.2e7.
-/

namespace OMA.S_oeis_a285517

/-- The morphism 0 -> 11, 1 -> 0011 on letters. -/
def sub : ℕ → List ℕ
  | 0 => [1, 1]
  | _ => [0, 0, 1, 1]

/-- The k-th iterate of the morphism, starting with the word 0. -/
def iter : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => (iter k).flatMap sub

/-- A285501 (offset 1): the n-th letter of the 0-limiting word, read off the even iterate 2n. -/
def b (n : ℕ) : ℕ := (iter (2 * n)).getD (n - 1) 0

/-- The left-to-right replacement 00 -> 0, 11 -> 1 on words. -/
def collapse : List ℕ → List ℕ
  | 0 :: 0 :: t => 0 :: collapse t
  | 1 :: 1 :: t => 1 :: collapse t
  | x :: t => x :: collapse t
  | [] => []

/-- A285515 (offset 1): the n-th letter of the {00->0, 11->1}-transform of A285501. -/
def c (n : ℕ) : ℕ := (collapse ((List.range (2 * n)).map (fun i => b (i + 1)))).getD (n - 1) 0

/-- A285517 (offset 1): positions of 1 in A285515. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun m => 0 < m ∧ c m = 1) (n - 1)

open Filter Topology in
/-- Kimberling's conjecture: a(n)/n tends to the golden ratio. -/
theorem main : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 ((1 + Real.sqrt 5) / 2)) := by
  sorry

end OMA.S_oeis_a285517
