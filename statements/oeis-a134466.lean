import Mathlib

/-!
# A134466: the binary number of the lexicographically first maximal-factor word

Source: https://oeis.org/A134466
Credit: @trnorga

For a binary word `w` let `blocks w` be the set of its contiguous blocks (factors), the empty block
included. A134457(n) counts the length-`n` binary words with the largest possible number of
distinct blocks, namely A006697(n) of them, and `c(n)` is the lexicographically first such word;
A134466(n) is `c(n)` read as a binary number, so `c(n)` is the length-`n` binary expansion of
A134466(n) padded with leading zeros.

The entry records the conjecture (M. F. Hasler, Dec 17 2007) that `a(n) = a(n-1)` for
n = 3, 6, 11, 20, ... = 2^k + k with k >= 1, which is the case where `c(n)` is `c(n-1)` with a 0
prepended. The b-file shows the equality at 3, 6, 11 and 20 and at no other n <= 28, and the
values listed are the n where two consecutive terms agree; `main` states that characterisation.
The degenerate index n = 1, where `a(1) = a(0) = 0` (the empty word), is outside A134466, which
starts at n = 1, so `main` covers n >= 2.

`scan` walks the candidates `m = 0, 1, ..., 2^n - 1` in increasing order and keeps `m` only when
its word has strictly more distinct blocks than the current best, so the fold returns the maximal
number of distinct blocks (A006697(n), first component) and the smallest `m` reaching it (second
component), which is the value of `c(n)`.
-/

namespace OMA.S_oeis_a134466

/-- The length-`n` binary word of `m`: its base-2 expansion, padded with leading zeros. -/
def word (n m : ℕ) : List Bool :=
  (List.range n).map fun i => (m / 2 ^ (n - 1 - i)) % 2 == 1

/-- The contiguous blocks (factors) of a binary word, the empty block included. -/
def blocks (w : List Bool) : Finset (List Bool) :=
  (((Finset.range (w.length + 1)).product (Finset.range (w.length + 1))).filter
      fun p => p.1 ≤ p.2).image fun p => (w.drop p.1).take (p.2 - p.1)

/-- The number of distinct blocks of a binary word. -/
def nblocks (w : List Bool) : ℕ := (blocks w).card

/-- One step of the scan: keep a candidate exactly when it beats the current best, so that ties
are won by the smallest `m`. -/
def scan (n : ℕ) (acc : ℕ × ℕ) (m : ℕ) : ℕ × ℕ :=
  if acc.1 < nblocks (word n m) then (nblocks (word n m), m) else acc

/-- The largest number of distinct blocks of a length-`n` binary word: A006697(n). -/
def maxBlocks (n : ℕ) : ℕ := ((List.range (2 ^ n)).foldl (scan n) (0, 0)).1

/-- A134466: the smallest `m < 2^n` whose length-`n` binary word has the maximal number of
distinct blocks, i.e. the value of the lexicographically first optimal word. -/
def a (n : ℕ) : ℕ := ((List.range (2 ^ n)).foldl (scan n) (0, 0)).2

/-- A134466: consecutive terms agree exactly at `n = 2 ^ k + k` with `k >= 1`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → (a n = a (n - 1) ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k + k) := by
  sorry

end OMA.S_oeis_a134466
