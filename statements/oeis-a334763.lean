import Mathlib

/-!
# OEIS A334763: ceiling of the circumradius of triangles with consecutive Ulam numbers as sides

Source: https://oeis.org/A334763
Credit: Sudharsan Rajendiran

A334763(n) (offset 2) is the ceiling of the circumradius of the triangle whose sides are the
consecutive Ulam numbers `U(n), U(n+1), U(n+2)` (A002858: `U(1) = 1`, `U(2) = 2`, and each later
term is the least number greater than the previous term that is the sum of two distinct earlier terms
in exactly one way). The OEIS entry conjectures that the triangles whose sides are consecutive Ulam
numbers are acute apart from `(1,2,3), (2,3,4), (3,4,6), (4,6,8), (6,8,11)` and `(16,18,26)`.

Conventions: `terms k` is the list of the first `k + 2` Ulam numbers, newest first, and `ulam n`
(offset 1) reads `U(n)` from it. Since `U(n) < U(n+1) < U(n+2)`, the triangle `(U(n), U(n+1), U(n+2))`
is acute iff `U(n+2)^2 < U(n)^2 + U(n+1)^2` (the degenerate triangle `(1,2,3)` is not acute). The
listed exceptions are the triangles starting at `n = 1, 2, 3, 4, 5, 9`. The circumradius is
`abc/(4A)` with the area `A` from Heron's formula. The definitions reproduce the listed data
(checked numerically).
-/

namespace OMA.S_oeis_a334763

/-- The next Ulam number after the list `L` (newest first): the least `m` greater than the newest
term that is the sum of two distinct terms of `L` in exactly one way. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | L.getD 0 0 < m ∧
    ((L.toFinset ×ˢ L.toFinset).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = m).card = 1}

/-- The first `k + 2` Ulam numbers, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- `U(n)`, the `n`-th Ulam number A002858(n) (offset 1). -/
noncomputable def ulam (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

/-- The circumradius `abc/(4A)` of a triangle with sides `x, y, z`, with `A` from Heron's formula. -/
noncomputable def circumradius (x y z : ℝ) : ℝ :=
  let s := (x + y + z) / 2
  x * y * z / (4 * Real.sqrt (s * (s - x) * (s - y) * (s - z)))

/-- A334763(n) (offset 2): the ceiling of the circumradius of the triangle with sides
`U(n), U(n+1), U(n+2)`. -/
noncomputable def a (n : ℕ) : ℤ :=
  ⌈circumradius (ulam n) (ulam (n + 1)) (ulam (n + 2))⌉

theorem main : ∀ n : ℕ, 1 ≤ n →
    ((ulam (n + 2)) ^ 2 < (ulam n) ^ 2 + (ulam (n + 1)) ^ 2 ↔
      n ∉ ({1, 2, 3, 4, 5, 9} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a334763
