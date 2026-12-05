import Mathlib

/-!
# A368281: fixed points of 0 -> 1^n, 1 -> 1^n 0 and the sequences k - a(floor(a(k-1)/n))

Source: https://oeis.org/A368281
Credit: @kristianstoyl

Name of A368281: "Table T(n,k) n>=1, k>=1, read by downwards antidiagonals
where the n-th row is the fixed point of the morphism 0->R(n), 1->R(n)0, where
R(n) is the n-th repunit (A002275)."

Conjecture (formula section of A368281, repeated in A368282; unsigned, so by
the author of both entries, Chai Wah Wu, Dec 19 2023): "Conjecture: if a(k) is the fixed point of
the morphism 0->R(n), 1->R(n)0, then the partial sum of a(k) is the
Hofstadter-like sequence b(k): b(0)=0, b(k) = k - b(floor(b(k-1)/n)), i.e.,
the partial sum of the n-th row of A368281 is the n-th row of A368282. The
cases n=1 and n=2 are known to be true (see A005206, A286389)."

A368282 is "Table T(n,k) with n>=1 and k>=0, read by downwards antidiagonals
where the n-th row is the sequence given by a(0) = 0 and
a(k) = k - a(floor(a(k-1)/n))."

Definitions used here.

* `sigma n` is the morphism: the letter 0 goes to the word of n ones (the
  repunit R(n) read as a word) and the letter 1 to n ones followed by a 0.
* `word n m` is the m-th iterate of the morphism on the one-letter word 1.
  Each iterate is an initial segment of the next one and `word n m` has at
  least m + 1 letters, so the fixed point is their common limit and its k-th
  letter (k >= 1) is `T n k = (word n k).getD (k - 1) 0`; the default value of
  `getD` is never used.
* `bSeq n k` is the list b(0), ..., b(k) of row n of A368282, built from the
  recurrence, and `b n k` is its last entry b(k). The recurrence only looks up
  indices floor(b(k-1)/n) <= k-1, so the default value of `getD` is never
  used, and b(j) <= j, so the natural subtraction never truncates.

Statement: for every n >= 1 and every k >= 0,
T(n,1) + ... + T(n,k) = b(n,k). This is the full conjecture, for all rows.

Data checks: `T` reproduces the first 55 terms listed in A368281 (ten
antidiagonals) and `b` reproduces all 87 terms listed in A368282; the identity
itself was also evaluated for n <= 6, k <= 7.
-/

namespace OMA.S_oeis_a368281

/-- The morphism `0 -> 1^n`, `1 -> 1^n 0`. -/
def sigma (n c : ℕ) : List ℕ :=
  if c = 0 then List.replicate n 1 else List.replicate n 1 ++ [0]

/-- The `m`-th iterate of the morphism applied to the word `1`. -/
def word (n : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | m + 1 => (word n m).flatMap (sigma n)

/-- A368281: `T n k` is the `k`-th letter (`k ≥ 1`) of the fixed point in row `n`. -/
def T (n k : ℕ) : ℕ := (word n k).getD (k - 1) 0

/-- The list `b(0), ..., b(k)` for row `n` of A368282. -/
def bSeq (n : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => bSeq n k ++ [(k + 1) - (bSeq n k).getD ((bSeq n k).getD k 0 / n) 0]

/-- A368282: `b(0) = 0`, `b(k) = k - b(floor(b(k-1)/n))`. -/
def b (n k : ℕ) : ℕ := (bSeq n k).getD k 0

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, ∑ j ∈ Finset.Icc 1 k, T n j = b n k := by
  sorry

end OMA.S_oeis_a368281
