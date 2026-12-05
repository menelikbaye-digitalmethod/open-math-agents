import Mathlib

/-!
# A334413: First differences of A101803.

Source: https://oeis.org/A334413 (and https://oeis.org/A101803)
Credit: @xor2k

Aresh Pourkavoos, in the comment section of A334413 (the entry is from Apr 28 2020):
  This is a non-homogenous Sturmian word, conjectured to be produced by the following recurrence
  relation: string S(0)=1; S(1)=10; S(n+2)=S(n+1)S(n)* for all natural n, where S(n)* denotes
  the reverse of S(n); a=S(infinity). Equivalently, a(n) is conjectured to be the fixed point of
  the morphism 0->101, 1->10101. [...]
(Michel Dekking, Aug 31 2020, adds that the morphism claim is proved in his comments in A006340.)

Both linked claims of this comment are formalized, completely, as one conjunction: a is the limit
of the words S(n), and a is the fixed point of the morphism 0->101, 1->10101 (the limit of its
iterates). Left out: the next comment of the entry (long parts of a appear in A005614), which is
another sentence, and Dekking's remarks, which are not conjectures.

Conventions:
* A101803 (offset 0) is the nearest integer to n*(phi-1), phi the golden ratio
  `Real.goldenRatio = (1 + √5)/2`; `round` is the Mathlib rounding (ties upward; n*(phi-1) is
  never a half-integer, so ties do not occur).
* A334413 (offset 0): `a n = A101803 (n + 1) - A101803 n`, the first differences, as integers.
* Words are lists of integers, letters indexed from 0. `S` is the recurrence of the comment with
  `S(n)*` the reverse `List.reverse`. `mu` is the morphism 0->101, 1->10101 on letters (every
  letter other than 0 is sent to 10101; only 0 and 1 occur), and `iter k` is its k-th iterate
  applied to the seed word 1 (both images begin with 1, so the fixed point starts with 1).
* Review flag (meaning of the limits): a word sequence w(n) has limit a when for each position i
  the i-th letter of w(n) exists and equals a(i) for all large n; this is how S(infinity) and the
  fixed point (the limit of the iterates of mu from 1) are stated.

Numerical check: a Python copy of the definitions gives
a = 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, ... (compared with DATA of A334413:
identical for all 89 terms; A101803 = 0, 1, 1, 2, 2, 3, 4, 4, 5, 6, ..., identical with DATA for
all 75 terms); every S(n) of length at most 3000 and the 6-th iterate of mu (6765 letters) are
prefixes of a.
-/

namespace OMA.S_oeis_a334413

open Real

/-- A101803 (offset 0): the nearest integer to n*(phi-1). -/
noncomputable def A101803 (n : ℕ) : ℤ := round ((n : ℝ) * (goldenRatio - 1))

/-- A334413 (offset 0): the first differences of A101803. -/
noncomputable def a (n : ℕ) : ℤ := A101803 (n + 1) - A101803 n

/-- The words S(0)=1, S(1)=10, S(n+2)=S(n+1)S(n)*, with S(n)* the reverse of S(n). -/
def S : ℕ → List ℤ
  | 0 => [1]
  | 1 => [1, 0]
  | n + 2 => S (n + 1) ++ (S n).reverse

/-- The morphism 0 -> 101, 1 -> 10101 on letters. -/
def mu (c : ℤ) : List ℤ := if c = 0 then [1, 0, 1] else [1, 0, 1, 0, 1]

/-- The k-th iterate of the morphism, starting with the word 1. -/
def iter : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => (iter k).flatMap mu

/-- The conjecture: a = S(infinity), and a is the fixed point of 0->101, 1->10101. -/
theorem main :
    (∀ i : ℕ, ∃ N : ℕ, ∀ n ≥ N, (S n)[i]? = some (a i)) ∧
    (∀ i : ℕ, ∃ N : ℕ, ∀ k ≥ N, (iter k)[i]? = some (a i)) := by
  sorry

end OMA.S_oeis_a334413
