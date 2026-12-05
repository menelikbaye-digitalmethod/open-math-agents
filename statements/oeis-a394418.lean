import Mathlib

/-!
# OEIS A394418: Unused number sharing a factor with a(n-1), closest to a(n-2), larger on ties

Source: https://oeis.org/A394418
Credit: Sudharsan Rajendiran

A394418 (offset 1): `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is an unused positive number that
shares a factor with `a(n-1)` while being as close as possible to `a(n-2)`; if two such numbers
exist then the larger is chosen. The entry (Scott R. Shannon) conjectures that eventually all
numbers will appear. We state: every positive integer `m` equals `a(n)` for some `n ≥ 1`.

Conventions: `terms k` lists the first `k + 2` terms, newest first, so for the list `l` of earlier
terms `a(n-1) = l.headD 0` and `a(n-2) = l.getD 1 0`. `Adm l m` says that `m` is positive, unused
and shares a factor with `a(n-1)` (`1 < Nat.gcd m (a(n-1))`). The least distance `d` from `a(n-2)`
of an admissible number is an `sInf` (the admissible set is nonempty, e.g. large multiples of
`a(n-1)`); the next term is `a(n-2) + d` if that is admissible (the larger choice on a tie) and
`a(n-2) - d` otherwise. Truncated subtraction is harmless: `0` is never admissible.
-/

namespace OMA.S_oeis_a394418

/-- `m` is admissible after the earlier terms `l` (newest first). -/
def Adm (l : List ℕ) (m : ℕ) : Prop := 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.headD 0)

/-- The least distance from `a(n-2)` of an admissible number. -/
noncomputable def gap (l : List ℕ) : ℕ :=
  sInf {d : ℕ | Adm l (l.getD 1 0 + d) ∨ Adm l (l.getD 1 0 - d)}

open Classical in
/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  if Adm l (l.getD 1 0 + gap l) then l.getD 1 0 + gap l else l.getD 1 0 - gap l

/-- The first `k + 2` terms of A394418, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A394418(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a394418
