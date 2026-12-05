import Mathlib

/-!
# OEIS A354575: coprime neighbours with distinct signed differences

Source: https://oeis.org/A354575
Credit: Sudharsan Rajendiran

A354575: `a(1) = 1`; for `n > 1`, `a(n)` is the smallest positive number that has not yet appeared
that is coprime to `a(n-1)` and such that the difference `a(n) - a(n-1)` is distinct from all previous
differences. Scott R. Shannon (June 2022) reports that in the first 200000 terms the fixed points are
`1, 2, 8, 35` and that it is likely no more exist; the sequence is also conjectured to be a
permutation of the positive integers. We state both claims as a conjunction.

Conventions: `terms k` is the list `[a(k+1), a(k), ..., a(1)]` (newest first); differences are signed
integers `a(j) - a(j-1)`. A next term always exists (any prime larger than all terms and all
differences qualifies), so `sInf` is not degenerate. The offset is 1: `a n = (terms (n - 1)).headD 0`
for `n ≥ 1` (the value at `n = 0` is junk and is excluded from both claims).
-/

namespace OMA.S_oeis_a354575

/-- Signed differences of a newest-first list: `[x₁ - x₂, x₂ - x₃, ...]`. -/
def diffs (L : List ℕ) : List ℤ := List.zipWith (fun x y => (x : ℤ) - y) L L.tail

/-- The next term after the newest-first list `L`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.Coprime m (L.headD 0) ∧ ((m : ℤ) - L.headD 0) ∉ diffs L}

/-- `terms k = [a(k+1), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A354575(n), for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

/-- The fixed points are exactly `1, 2, 8, 35`, and the sequence is a permutation of the positive
integers. -/
theorem main :
    {n : ℕ | 1 ≤ n ∧ a n = n} = {1, 2, 8, 35} ∧
      Set.BijOn a {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n} := by
  sorry

end OMA.S_oeis_a354575
