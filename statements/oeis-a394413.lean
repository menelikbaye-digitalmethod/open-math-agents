import Mathlib

/-!
# OEIS A394413: unused number sharing a factor with a(n-1), as close as possible to a(n-2)

Source: https://oeis.org/A394413
Credit: Sudharsan Rajendiran

A394413: `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is an unused positive number that shares a
factor with `a(n-1)` while being as close as possible to `a(n-2)`; if two such numbers exist then
the smaller is chosen. Scott R. Shannon conjectures that eventually all numbers will appear; we
state that every positive integer occurs in the sequence.

Conventions: `terms k = [a(k+2), ..., a(1)]` (newest first). `Adm l m` says `m` is positive,
unused (`m ∉ l`) and `gcd(m, a(n-1)) > 1`, where `a(n-1)` is the head of `l`; the distance to
`a(n-2)` (the second entry of `l`) is `Int.natAbs (m - a(n-2))`. `next l` is the least admissible
`m` whose distance is minimal among all admissible numbers (this realizes the tie-break to the
smaller one; admissible numbers always exist, e.g. unused multiples of `a(n-1)`).
-/

namespace OMA.S_oeis_a394413

/-- `m` is admissible after the terms `l` (newest first). -/
def Adm (l : List ℕ) (m : ℕ) : Prop := 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.headD 0)

/-- The distance from `m` to `a(n-2)`, the second entry of `l`. -/
def dist (l : List ℕ) (m : ℕ) : ℕ := Int.natAbs ((m : ℤ) - (l.getD 1 0 : ℤ))

/-- The next term: the smallest admissible number at minimal distance from `a(n-2)`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | Adm l m ∧ ∀ m', Adm l m' → dist l m ≤ dist l m'}

/-- `terms k = [a(k+2), ..., a(2), a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A394413(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a394413
