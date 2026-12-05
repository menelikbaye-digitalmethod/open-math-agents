import Mathlib

/-!
# OEIS A397219: an EKG-like Pascal triangle

Source: https://oeis.org/A397219
Credit: Sudharsan Rajendiran

A397219 is the triangle [T(n,k), n >= 0, 0 <= k <= n], read by rows, with T(0,0) = 2 and, filling
entries left to right and top to bottom, each entry the smallest number not yet used that has a
common factor (gcd > 1) with each earlier adjacent entry: T(n,0) is adjacent to T(n-1,0); for
1 <= k <= n-1, T(n,k) is adjacent to T(n-1,k-1), T(n-1,k) and T(n,k-1); and T(n,n) is adjacent to
T(n-1,n-1) and T(n,n-1) (formal definition in the entry). It is conjectured that every number
greater than 1 appears. We state this conjecture.

Conventions: the offset is 1, a(i) being the i-th entry in reading order; the entry T(n,k) sits at
0-based position n(n+1)/2 + k of the list `build N` of the first N entries. The smallest unused
number is taken with `sInf` (such numbers always exist, e.g. large multiples of the neighbours).
-/

namespace OMA.S_oeis_a397219

/-- The 0-based reading-order position of T(n,k). -/
def idx (n k : ℕ) : ℕ := n * (n + 1) / 2 + k

/-- The row n of the entry at 0-based position N. -/
def row (N : ℕ) : ℕ := Nat.findGreatest (fun n => n * (n + 1) / 2 ≤ N) N

/-- The column k of the entry at 0-based position N. -/
def col (N : ℕ) : ℕ := N - row N * (row N + 1) / 2

/-- The smallest number not in `l` sharing a factor with every earlier neighbour of T(n,k),
where `l` lists the earlier entries in reading order. -/
noncomputable def next (l : List ℕ) (n k : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ m ∉ l ∧
    (k < n → 1 < Nat.gcd m (l.getD (idx (n - 1) k) 0)) ∧
    (0 < k → 1 < Nat.gcd m (l.getD (idx (n - 1) (k - 1)) 0) ∧
      1 < Nat.gcd m (l.getD (idx n (k - 1)) 0))}

/-- The first N entries of the triangle in reading order. -/
noncomputable def build : ℕ → List ℕ
  | 0 => []
  | N + 1 => build N ++ [if N = 0 then 2 else next (build N) (row N) (col N)]

/-- A397219(i), the i-th entry in reading order (i >= 1). -/
noncomputable def a (i : ℕ) : ℕ := (build i).getD (i - 1) 0

theorem main : ∀ m : ℕ, 2 ≤ m → ∃ i : ℕ, 1 ≤ i ∧ a i = m := by
  sorry

end OMA.S_oeis_a397219
