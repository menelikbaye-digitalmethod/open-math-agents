import Mathlib

/-!
# A284391: 1-limiting word of the morphism 0 -> 1, 1 -> 001.

Source: https://oeis.org/A284391 (and https://oeis.org/A284388 for the 0-limiting word)
Credit: @xor2k

Clark Kimberling, in the comment section of A284391 (the entry is from Mar 30 2017):
  The morphism 0 -> 1, 1 -> 001 has two limiting words. If the number of iterations is even,
  the 0-word evolves from 0 -> 1 -> 001 -> 11001 -> 00100111001; if the number of iterations is
  odd, the 1-word evolves from 0 -> 1 -> 001 -> 11001 -> 00100111001 -> 110011100100100111001,
  as in A284391. [...]
  Conjecture: the limiting frequency of 0's in both limiting words is 1/2.

Only this conjecture sentence is formalized, completely (both limiting words). Left out: the two
separate conjectures of Adnan Baysal (Aug 06 2023) in the same entry, on replacing runs of 1s and
distances between consecutive 1s, which are other sentences by another author.

Conventions:
* `sub` is the morphism on letters, `iter k` is the k-th iterate of the morphism applied to the
  seed word 0, as in the entry and in its Mathematica program (Nest from {0}).
* The even iterates of 0 are prefixes of each other (iter 2 = 001 begins with 0), and so are the
  odd iterates (iter 3 = 11001 begins with 1). The 1-limiting word (A284391, offset 1) is the
  limit of the odd iterates, the 0-limiting word (A284388, offset 1) the limit of the even ones.
  Review flag (definition of the limit words): `a n` is the n-th letter of iterate 2n+1,
  `(iter (2 * n + 1))[n - 1]`, and `b n` is the n-th letter of iterate 2n; these iterates have
  length at least n, and the n-th letter of iter (2k+1), resp. iter (2k), does not depend on k
  for k ≥ n. `a 0 = b 0 = 0` are junk values that are not used.
* The limiting frequency of 0's in a word w is the limit, as n tends to infinity, of the number of
  0's among the first n letters w(1), ..., w(n), divided by n.

Numerical check: a Python copy of the definitions gives
a = 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, ... and
b = 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, ...
(compared with DATA of A284391 and A284388: identical for all 86 terms each); on the first 10^6
letters the number of 0's differs from the number of 1's by at most 11, resp. 12, in every prefix.
-/

namespace OMA.S_oeis_a284391

/-- The morphism 0 -> 1, 1 -> 001 on letters. -/
def sub : ℕ → List ℕ
  | 0 => [1]
  | _ => [0, 0, 1]

/-- The k-th iterate of the morphism, starting with the word 0. -/
def iter : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => (iter k).flatMap sub

/-- A284391 (offset 1): the n-th letter of the 1-limiting word, read off the odd iterate 2n+1. -/
def a (n : ℕ) : ℕ := (iter (2 * n + 1)).getD (n - 1) 0

/-- A284388 (offset 1): the n-th letter of the 0-limiting word, read off the even iterate 2n. -/
def b (n : ℕ) : ℕ := (iter (2 * n)).getD (n - 1) 0

/-- The number of 0's among the first n letters w(1), ..., w(n) of a word w. -/
def zeros (w : ℕ → ℕ) (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun m => w m = 0)).card

open Filter Topology in
/-- Kimberling's conjecture: the limiting frequency of 0's in both limiting words is 1/2. -/
theorem main :
    Tendsto (fun n : ℕ => (zeros a n : ℝ) / n) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n : ℕ => (zeros b n : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  sorry

end OMA.S_oeis_a284391
