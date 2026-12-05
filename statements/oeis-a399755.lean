import Mathlib

/-!
# A399755: more than one class of solutions iff A399491(k) < 4k^3 + 3k

Source: https://oeis.org/A399755
Credit: @marcusbuffett

A399755 lists the `k` such that the generalized Pell equation `x^2 - (k^2+1)(y^2+1) = 0`,
that is `x^2 - (k^2+1) y^2 = k^2+1`, has more than one fundamental solution. A399491(k) is the
smallest `m > k` such that `(k^2+1)(m^2+1)` is a perfect square.

Conjecture (entry comment): `A399491(k) < 4k^3 + 3k` if and only if `k` is a term of A399755.

Reading of the source: fundamental solutions are representatives of the classes of integer
solutions, two solutions `(x, y)` and `(r, s)` lying in the same class when
`x + y sqrt(D) = (r + s sqrt(D)) (u + v sqrt(D))` for an integer solution `(u, v)` of
`u^2 - D v^2 = 1`, with `D = k^2 + 1` (Nagell; Robertson). So `k` is a term when two integer
solutions lie in different classes. Indices are positive, as in the entry.
-/

namespace OMA.S_oeis_a399755

/-- `(x, y)` solves `x^2 - (k^2+1)(y^2+1) = 0`. -/
def IsSolution (k : ℕ) (x y : ℤ) : Prop :=
  x ^ 2 - ((k : ℤ) ^ 2 + 1) * (y ^ 2 + 1) = 0

/-- `(x, y)` and `(r, s)` lie in the same class: `x + y √D = (r + s √D)(u + v √D)` for a
solution `(u, v)` of `u^2 - D v^2 = 1`, where `D = k^2 + 1`. -/
def SameClass (k : ℕ) (x y r s : ℤ) : Prop :=
  ∃ u v : ℤ, u ^ 2 - ((k : ℤ) ^ 2 + 1) * v ^ 2 = 1 ∧
    x = r * u + ((k : ℤ) ^ 2 + 1) * s * v ∧ y = r * v + s * u

/-- `k` is a term of A399755: the equation has more than one class of solutions. -/
def InA399755 (k : ℕ) : Prop :=
  ∃ x y r s : ℤ, IsSolution k x y ∧ IsSolution k r s ∧ ¬ SameClass k x y r s

/-- A399491(k): the smallest `m > k` such that `(k^2+1)(m^2+1)` is a perfect square. -/
noncomputable def a399491 (k : ℕ) : ℕ :=
  sInf {m : ℕ | k < m ∧ IsSquare ((k ^ 2 + 1) * (m ^ 2 + 1))}

theorem main : ∀ k : ℕ, 0 < k → (a399491 k < 4 * k ^ 3 + 3 * k ↔ InA399755 k) := by
  sorry

end OMA.S_oeis_a399755
