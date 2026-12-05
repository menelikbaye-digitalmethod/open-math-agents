import Mathlib

/-!
# OEIS A336351: Cyclic arrangements of {1, ..., 6n-3} with every three neighbors in AP

Source: https://oeis.org/A336351
Credit: Sudharsan Rajendiran

A336351(n) is the number of cyclic arrangements of `{1, 2, ..., 6n-3}` (up to rotation and reversal)
such that any three neighbors can be reordered into an arithmetic progression; offset 1. The entry
proves that no such arrangement of `{1, ..., k}` exists when `k` is not divisible by `3`, and
F. A. C. Cariboni (Jul 2020) conjectured that none exists when `k == 0 (mod 6)` (verified for
`k <= 114`), which is why the sequence only uses `k = 6n - 3`. We state that conjecture: for every
positive `k` divisible by `6` there is no such cyclic arrangement of `{1, ..., k}`.

Conventions: a cyclic arrangement of `{1, ..., k}` is encoded as a `k`-periodic function
`f : ℕ → ℕ` (`f (i + k) = f i`) whose values on positions `0, ..., k-1` are exactly `{1, ..., k}`;
the neighbors at positions `i, i+1, i+2` (read cyclically) are `f i, f (i+1), f (i+2)`. Three
numbers can be reordered into an arithmetic progression iff one of them is the average of the other
two. Rotations and reversals are irrelevant for a nonexistence claim.
-/

namespace OMA.S_oeis_a336351

/-- The three numbers `x, y, z` can be reordered into an arithmetic progression. -/
def IsAPTriple (x y z : ℕ) : Prop :=
  2 * x = y + z ∨ 2 * y = x + z ∨ 2 * z = x + y

/-- `f` encodes a cyclic arrangement of `{1, ..., k}` in which every three neighbors can be
reordered into an arithmetic progression. -/
def GoodArrangement (k : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i, f (i + k) = f i) ∧ (Finset.range k).image f = Finset.Icc 1 k ∧
    ∀ i, IsAPTriple (f i) (f (i + 1)) (f (i + 2))

theorem main : ∀ k : ℕ, 0 < k → 6 ∣ k → ¬ ∃ f : ℕ → ℕ, GoodArrangement k f := by
  sorry

end OMA.S_oeis_a336351
