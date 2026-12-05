import Mathlib

/-!
# A359799: a(1) = 1, a(2) = 3; for n > 2, a(n) is the smallest positive number which has not appeared that shares a factor with |a(n-1) - a(n-2)| while the difference |a(n) - a(n-1)| is distinct from all previous differences |a(i) - a(i-1)|, i=2..n-1.

Source: https://oeis.org/A359799
Credit: @MBMMurad

Conjecture (stated in A359799): "The sequence is conjectured to be a permutation of the positive
integers."

Formalization notes:
* Read literally, the name gives a(3) = 2 (2 shares the factor 2 with |3 - 1| = 2, and |2 - 3| = 1
  is a new difference), after which there is no a(4): |a(3) - a(2)| = 1 shares no factor with any
  number. The data have a(3) = 6 instead: a term is never taken at distance 1 from its predecessor,
  which is exactly the choice that would end the sequence. We include that condition
  (`Nat.dist m x ≠ 1`); with it the definition reproduces all 73 terms of the data
  (1, 3, 6, 12, 2, 10, 14, 26, 4, 11, 28, 17, ...).
* `pre n` is the list `[a(1), ..., a(n)]` and `a n` is its last entry (`a 0 = 0` is unused).
  `Nat.dist u v = |u - v|`, and `diffs l` lists the consecutive differences of `l`.
* "Shares a factor with d" is `1 < Nat.gcd m d`. Every step has candidates (the last difference
  `d` is at least 2, and large multiples of `d` are unused and at new distances), so `sInf` is the
  actual minimum.
* "Permutation of the positive integers" is `Set.BijOn a {n | 0 < n} {m | 0 < m}`.
-/

namespace OMA.S_oeis_a359799

/-- The consecutive differences `|l₀ - l₁|, |l₁ - l₂|, ...` of a list. -/
def diffs (l : List ℕ) : List ℕ :=
  List.zipWith Nat.dist l l.tail

/-- `pre n = [a(1), ..., a(n)]`. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | 2 => [1, 3]
  | n + 3 =>
    let p := pre (n + 2)
    let x := p.getLastD 0
    let y := p.dropLast.getLastD 0
    p ++ [sInf {m | 0 < m ∧ m ∉ p ∧ 1 < Nat.gcd m (Nat.dist x y) ∧
      Nat.dist m x ∉ diffs p ∧ Nat.dist m x ≠ 1}]

/-- The `n`-th term `a(n)` of A359799 (for `n ≥ 1`). -/
noncomputable def a (n : ℕ) : ℕ :=
  (pre n).getLastD 0

/-- A359799 is a permutation of the positive integers. -/
theorem main : Set.BijOn a {n | 0 < n} {m | 0 < m} := by
  sorry

end OMA.S_oeis_a359799
