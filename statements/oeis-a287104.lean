import Mathlib

/-!
# A287104: Start with 0 and repeatedly substitute 0->10, 1->12, 2->0.

Source: https://oeis.org/A287104
Credit: @xor2k

Clark Kimberling, in the comment section of A287104 (the entry is from May 2017):
  The fixed point of the morphism 0->10, 1->12, 2->0. Let u be the sequence of positions of 0,
  and likewise, v for 1 and w for 2. [...]
  Conjecture: if n >=2, then u(n) - u(n-1) is in {2,3,4}, v(n) - v(n-1) is in {2,3}, and
  w(n) - w(n-1) is in {3,4,5}.
(Michel Dekking, Sep 15 2019, adds that A287105, A287106, A287107 contain proofs.)

Only this conjecture sentence is formalized, completely (all three membership claims, for every
n ≥ 2). Left out: the separate numerical observation of the same comment (it appears that
1/U + 1/V + 1/W = 1 for the limits U, V, W of u(n)/n, v(n)/n, w(n)/n), which is another sentence.

Conventions:
* `sub` is the morphism on letters, `iter k` is the k-th iterate of the substitution applied to the
  seed word 0, as in the name and in the Mathematica program of the entry (Nest from {0}).
* Review flag (definition of the limit word): the iterates of 0 are 0, 10, 1210, 1201210, ... and
  are not prefixes of each other, but the k-th iterate is the (k-1)-th iterate of 1 followed by the
  (k-1)-th iterate of 0, and the iterates of 1 are prefixes of each other and of length at least k.
  So the n-th letter of the k-th iterate is the same for every k ≥ n; this common value is the
  n-th letter of the fixed point (offset 1). Here `a n` is the n-th letter of the n-th iterate,
  `(iter n)[n - 1]`. (The proof file proves that the n-th letter of `iter k` equals `a n` for all
  k ≥ n ≥ 1.) `a 0 = 0` is a junk value that is not used.
* u, v, w (A287105, A287106, A287107, offset 1) are the positions m ≥ 1 of the letters 0, 1, 2 in
  increasing order: `u n = Nat.nth (fun m => 0 < m ∧ a m = 0) (n - 1)` and likewise v, w.
* The differences are natural number differences (the positions are increasing, and the claimed
  values are positive, so truncated subtraction loses nothing).

Numerical check: a Python copy of the definitions gives
a = 1, 2, 0, 1, 0, 1, 2, 1, 0, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 1, ... (compared with DATA of
A287104: identical for the first 86 terms), u = 3, 5, 9, 12, 16, 19, 21, 24, 28, 31, ...,
v = 1, 4, 6, 8, 10, 13, 15, 17, 20, 22, ..., w = 2, 7, 11, 14, 18, 23, 26, 30, 35, 39, ...
(compared with DATA of A287105, A287106, A287107: identical for all 59, 61, 57 terms), and on the
first 10^5 letters the sets of differences are exactly {2,3,4}, {2,3}, {3,4,5}.
-/

namespace OMA.S_oeis_a287104

/-- The morphism 0 -> 10, 1 -> 12, 2 -> 0 on letters. -/
def sub : ℕ → List ℕ
  | 0 => [1, 0]
  | 1 => [1, 2]
  | _ => [0]

/-- The k-th iterate of the substitution, starting with the word 0. -/
def iter : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => (iter k).flatMap sub

/-- A287104 (offset 1): the n-th letter of the limit word, read off the n-th iterate. -/
def a (n : ℕ) : ℕ := (iter n).getD (n - 1) 0

/-- A287105 (offset 1): positions of 0. -/
noncomputable def u (n : ℕ) : ℕ := Nat.nth (fun m => 0 < m ∧ a m = 0) (n - 1)

/-- A287106 (offset 1): positions of 1. -/
noncomputable def v (n : ℕ) : ℕ := Nat.nth (fun m => 0 < m ∧ a m = 1) (n - 1)

/-- A287107 (offset 1): positions of 2. -/
noncomputable def w (n : ℕ) : ℕ := Nat.nth (fun m => 0 < m ∧ a m = 2) (n - 1)

/-- Kimberling's conjecture on the gaps between consecutive positions of each letter. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    u n - u (n - 1) ∈ ({2, 3, 4} : Set ℕ) ∧
    v n - v (n - 1) ∈ ({2, 3} : Set ℕ) ∧
    w n - w (n - 1) ∈ ({3, 4, 5} : Set ℕ) := by
  sorry

end OMA.S_oeis_a287104
