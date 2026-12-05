import Mathlib

/-!
# OEIS A397297: index of n in the EKG-Pascal triangle A397219

Source: https://oeis.org/A397297
Credit: Sudharsan Rajendiran

A397297(n) is the index of `n` in A397219, or -1 if `n` never appears (offset 2). It is
conjectured that every number `>= 2` appears in A397219, i.e. that A397297 never takes the
value -1; this is what we state.

A397219 is the Pascal-like triangle `T(n,k)`, `n >= 0`, `0 <= k <= n`, read by rows (offset 1):
`T(0,0) = 2`; for `n > 0`, `T(n,0)` is the smallest unused number `m` with `gcd(m, T(n-1,0)) > 1`;
for `n > 0` and `1 <= k <= n-1`, `T(n,k)` is the smallest unused `m` with `gcd(m, T(n-1,k-1)) > 1`,
`gcd(m, T(n-1,k)) > 1` and `gcd(m, T(n,k-1)) > 1`; and for `n > 0`, `T(n,n)` is the smallest unused
`m` with `gcd(m, T(n-1,n-1)) > 1` and `gcd(m, T(n,n-1)) > 1`.

Conventions: the triangle is stored flat in reading order: `terms j` is the list of the first
`j + 1` entries (oldest first), and the entry at flat position `j >= 1` lies in row `row j`, the
least `n` with `j < tri (n+1)` where `tri n = n(n+1)/2`, and column `k = j - tri n`. Its neighbors
`T(n-1,k-1)`, `T(n-1,k)`, `T(n,k-1)` are at flat positions `tri (n-1) + k - 1`, `tri (n-1) + k` and
`j - 1`; the three cases above are exactly: the first and third conditions apply when `k >= 1`, the
second when `k < n`. `next` takes the `sInf` of the admissible positive `m` (unused multiples of
the relevant entries' product exist). `A397219 i = (terms (i-1)).getD (i-1) 0` for `i >= 1`.
-/

namespace OMA.S_oeis_a397297

/-- The triangular number `n(n+1)/2`. -/
def tri (n : ℕ) : ℕ := n * (n + 1) / 2

/-- The row of flat position `j`. -/
noncomputable def row (j : ℕ) : ℕ := sInf {n | j < tri (n + 1)}

/-- The entry at flat position `j` given the earlier entries `L` (oldest first, `L.length = j`). -/
noncomputable def next (j : ℕ) (L : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ L ∧
    (1 ≤ j - tri (row j) → 1 < Nat.gcd m (L.getD (tri (row j - 1) + (j - tri (row j)) - 1) 0)) ∧
    (j - tri (row j) < row j → 1 < Nat.gcd m (L.getD (tri (row j - 1) + (j - tri (row j))) 0)) ∧
    (1 ≤ j - tri (row j) → 1 < Nat.gcd m (L.getD (j - 1) 0))}

/-- `terms j`: the first `j + 1` entries of A397219 in reading order. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2]
  | j + 1 => terms j ++ [next (j + 1) (terms j)]

/-- A397219(i) for `i ≥ 1`. -/
noncomputable def A397219 (i : ℕ) : ℕ := (terms (i - 1)).getD (i - 1) 0

theorem main : ∀ m : ℕ, 2 ≤ m → ∃ i : ℕ, 1 ≤ i ∧ A397219 i = m := by
  sorry

end OMA.S_oeis_a397297
