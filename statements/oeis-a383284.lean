import Mathlib

/-!
# OEIS A383284: restricted growth transform of the LCM-transform of the EKG sequence

Source: https://oeis.org/A383284
Credit: Sudharsan Rajendiran

Let `e` be the EKG sequence A064413: `e(1) = 1`, `e(2) = 2`, and for `n > 2`, `e(n)` is the
smallest number not already used which shares a factor with `e(n-1)`. Its LCM-transform A265576
is `f(n) = lcm(e(1), ..., e(n)) / lcm(e(1), ..., e(n-1))` (the empty lcm being `1`). A383284 is
the lexicographically earliest infinite sequence such that `a(i) = a(j)` implies
`f(i) = f(j)`, i.e. the restricted growth sequence transform of A265576. The entry conjectures
`a(n) = 1 + A000720(A265576(n))` (noting that this holds if A265576 has no composite terms).
We state this formula for all `n ≥ 1`.

Conventions: `ekgTab n = [e(1), ..., e(n)]`; positive numbers only. The restricted growth
transform (as identified in the entry) is: `a(n)` is the number of indices `i ≤ n` at which a
new value of `f` appears (`f(j) ≠ f(i)` for all `1 ≤ j < i`) and such that `f(n)` has not
appeared before index `i`; this is `1 +` the number of distinct values of `f` that appear
before the first occurrence of `f(n)`. A000720 is `Nat.primeCounting`.
-/

namespace OMA.S_oeis_a383284

/-- `ekgTab n = [e(1), ..., e(n)]`, the first `n` terms of the EKG sequence A064413. -/
noncomputable def ekgTab : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | 2 => [1, 2]
  | n + 3 =>
    ekgTab (n + 2) ++
      [sInf {m : ℕ | 1 ≤ m ∧ m ∉ ekgTab (n + 2) ∧
        1 < Nat.gcd m ((ekgTab (n + 2)).getD (n + 1) 0)}]

/-- `lcm(e(1), ..., e(n))`. -/
noncomputable def lcmUpTo (n : ℕ) : ℕ := (ekgTab n).foldr Nat.lcm 1

/-- A265576(n): the LCM-transform of the EKG sequence. -/
noncomputable def f (n : ℕ) : ℕ := lcmUpTo n / lcmUpTo (n - 1)

open Classical in
/-- A383284(n): the restricted growth sequence transform of A265576. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun i =>
    (∀ j ∈ Finset.Ico 1 i, f j ≠ f i) ∧ ∀ k ∈ Finset.Ico 1 i, f k ≠ f n).card

theorem main : ∀ n : ℕ, 1 ≤ n → a n = 1 + Nat.primeCounting (f n) := by
  sorry

end OMA.S_oeis_a383284
