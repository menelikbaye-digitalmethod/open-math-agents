import Mathlib

/-!
# OEIS A226978: fully symmetric dissections of an n X n square into squares with integer sides

Source: https://oeis.org/A226978
Credit: Sudharsan Rajendiran

A226978(n) (offset 1) is the number of ways to cut an `n X n` square into squares with integer
sides, reduced for symmetry, where the orbits under the symmetry group `D4` of the square have one
element; i.e. (Walter Trump, Dec 15 2022) the number of fully symmetric dissections of an `n X n`
square into squares with integer sides. Walter Trump conjectured (Dec 15 2022) that for `n > 3`
this number is a multiple of 4.

Conventions: a square piece is a triple `(x, y, s)` with `s >= 1`, `x + s <= n`, `y + s <= n`; it
covers the unit cells `(i, j)` with `x <= i < x + s` and `y <= j < y + s`. A dissection is a finite
set of pieces covering every cell of the `n X n` grid exactly once. It is fully symmetric if it is
invariant under the rotation `(i, j) ↦ (j, n - 1 - i)` and the reflection `(i, j) ↦ (j, i)` (which
generate `D4`); on pieces these act by `(x, y, s) ↦ (y, n - x - s, s)` and `(x, y, s) ↦ (y, x, s)`.
The definition reproduces the data `1, 2, 2, 4, 4, 12, 8, 44, 32, 228, 148, 1632, 912, 16004`.
-/

namespace OMA.S_oeis_a226978

/-- The possible square pieces `(x, y, s)` in an `n X n` grid. -/
def pieces (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n ×ˢ Finset.Icc 1 n).filter
    (fun q => q.1 + q.2.2 ≤ n ∧ q.2.1 + q.2.2 ≤ n)

/-- The piece `q = (x, y, s)` covers the cell `(i, j)`. -/
abbrev Covers (q : ℕ × ℕ × ℕ) (i j : ℕ) : Prop :=
  q.1 ≤ i ∧ i < q.1 + q.2.2 ∧ q.2.1 ≤ j ∧ j < q.2.1 + q.2.2

/-- `D` is a fully symmetric dissection of the `n X n` square. -/
def IsSymDissection (n : ℕ) (D : Finset (ℕ × ℕ × ℕ)) : Prop :=
  (∀ i < n, ∀ j < n, (D.filter (fun q => Covers q i j)).card = 1) ∧
    ∀ q ∈ D, (q.2.1, n - q.1 - q.2.2, q.2.2) ∈ D ∧ (q.2.1, q.1, q.2.2) ∈ D

open Classical in
/-- A226978(n): the number of fully symmetric dissections of the `n X n` square. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((pieces n).powerset.filter (fun D => IsSymDissection n D)).card

theorem main : ∀ n : ℕ, 3 < n → 4 ∣ a n := by
  sorry

end OMA.S_oeis_a226978
