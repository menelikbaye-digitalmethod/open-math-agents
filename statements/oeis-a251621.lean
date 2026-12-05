import Mathlib

/-!
# A251621: run lengths in A249943

Source: https://oeis.org/A251621
Credit: @trnorga

A098550 is the Yellowstone permutation: `y(1) = 1`, `y(2) = 2`, `y(3) = 3`, and for `n > 3`,
`y(n)` is the smallest number not occurring earlier having at least one common factor with
`y(n-2)` but none with `y(n-1)`. A249943 maps `n` to the smallest `k` such that `1, ..., n` all
occur among `y(1), ..., y(k)` (and to `0` if there is no such `k`, the OEIS convention). A251621
is the sequence of lengths of the maximal blocks of equal values of A249943, with data
`1, 1, 1, 1, 1, 1, 3, 1, 2, 4, ...` (offset 1).

The entry (Vladimir Shevelev, Dec 2014) states: connection with prime gaps, conjecturally, for
`n >= 13`, `a(n) = A001223(n-5)`, where A001223 is the sequence of prime gaps with offset 1,
`A001223(m) = prime(m+1) - prime(m)`. Writing `prime(k)` as `Nat.nth Nat.Prime (k - 1)`, this is
the statement below. Bradley Klee noted that this conjecture is equivalent to his conjectures in
A251416; the entry records no proof and no refutation, and no later comment undercuts it. (The
entry also derives a conjectural formula for `prime(n)`, `n >= 8`, as a corollary.)

Conventions: A098550 is kept newest first, so `y(n-1)` is the head of the list and `y(n-2)` its
second entry; `next` is the `sInf` of the admissible candidates (nonempty: `y(n-2)` times a prime
larger than every prime used so far is admissible). The block boundaries `bnd` use `sInf` as
well; `a(n) = bnd n - bnd (n-1)` is the length of the `n`-th block.
-/

namespace OMA.S_oeis_a251621

/-- The term of A098550 following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | m ∉ l ∧ 1 < Nat.gcd m (l.getD 1 0) ∧ Nat.gcd m (l.headD 0) = 1}

/-- The first `k + 3` terms of A098550, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A098550(n) for `n >= 1` (`y 0 = 0` is a placeholder outside the offset). -/
noncomputable def y (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

/-- A249943(n): the smallest `k` such that `1, ..., n` all occur among `y 1, ..., y k`;
`0` if there is no such `k`. -/
noncomputable def S (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∀ m : ℕ, 1 ≤ m → m ≤ n → ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ y i = m}

/-- The last index of the `r`-th maximal block of equal values of A249943 (`bnd 0 = 0`), so that
the `r`-th block is the index range `bnd (r-1) + 1, ..., bnd r`. -/
noncomputable def bnd : ℕ → ℕ
  | 0 => 0
  | r + 1 => sInf {j : ℕ | bnd r < j ∧ S j ≠ S (bnd r + 1)}

/-- A251621(n): the length of the `n`-th maximal block of equal values of A249943. -/
noncomputable def a (n : ℕ) : ℕ := bnd n - bnd (n - 1)

theorem main : ∀ n : ℕ, 13 ≤ n →
    a n = Nat.nth Nat.Prime (n - 5) - Nat.nth Nat.Prime (n - 6) := by
  sorry

end OMA.S_oeis_a251621
