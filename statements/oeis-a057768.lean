import Mathlib

/-!
# A057768: Decompositions of 2n-1 into a prime lucky number and a twin even-lucky number

Source: https://oeis.org/A057768
Credit: @jsnider3

Naohiro Nomoto, Nov 01 2000: Conjecture: this sequence is always positive (with n>2).

## Conventions

* The offset field says 0, but the worked examples label the first three terms
  `a(1) = a(2) = 0` and `a(3) = 1`. We use those labels and the stated range `n > 2`.
* The lucky sieve starts with the odds (A000959), the even-lucky sieve with the
  positive evens (A045954). Both use the second survivor as the first step size.
  Deletion positions are one-based. Running on a prefix gives the same surviving
  prefix, since deletions depend only on positions and earlier step sizes.
* A031157 consists of prime lucky numbers. A045955 and A045956 are the lower
  and upper members of even-lucky pairs at distance two. Either member qualifies,
  and a member with two neighbors is counted once.
-/

namespace OMA.S_oeis_a057768

/-- Sieve a finite initial list. Once the next step exceeds its length,
all later stages leave this prefix fixed. -/
def sieve (xs : List ℕ) : List ℕ :=
  (List.range xs.length).foldl (fun ys k =>
    let step := ys[k + 1]?.getD (ys.length + 1)
    ys.zipIdx.filterMap fun (x, i) => if (i + 1) % step = 0 then none else some x) xs

def a (n : ℕ) : ℕ :=
  let target := 2 * n - 1
  let odds := sieve ((List.range n).map fun i => 2 * i + 1)
  -- Include the upper neighbor even when it exceeds the target.
  let evens := sieve ((List.range (n + 1)).map fun i => 2 * i + 2)
  (odds.filter fun p =>
    let q := target - p
    decide p.Prime && evens.contains q &&
      (evens.contains (q + 2) || evens.contains (q - 2))).length

theorem main : ∀ n : ℕ, 2 < n → 0 < a n := by
  sorry

end OMA.S_oeis_a057768
