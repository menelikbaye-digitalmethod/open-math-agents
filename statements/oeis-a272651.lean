import Mathlib

/-!
# A272651: the no-three-in-line problem

Source: https://oeis.org/A272651
Credit: @jarrettbranch

A272651 is the no-3-in-line problem: the maximal number of points from an `n X n` square grid so that
no three lie on a line: `1, 4, 6, 8, 10, ...`. The entry records:
*It is conjectured that a(n) < 2*n for all sufficiently large n.*

Conventions:
* The grid is `Fin n × Fin n`. Three distinct points `(x₁,y₁), (x₂,y₂), (x₃,y₃)` are collinear when
  `(x₂ - x₁)(y₃ - y₁) = (x₃ - x₁)(y₂ - y₁)` in `ℤ`.
* `a n` is the largest size of a set of grid points with no three distinct collinear points. Sizes
  are bounded by `n^2`, so `sSup` is the maximum.
-/

namespace OMA.S_oeis_a272651

/-- Three points of the plane lattice are collinear. -/
def Collinear3 (p q r : ℤ × ℤ) : Prop := (q.1 - p.1) * (r.2 - p.2) = (r.1 - p.1) * (q.2 - p.2)

/-- No three distinct points of `S` (viewed in `ℤ × ℤ`) lie on a line. -/
def NoThreeInLine {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
    ¬ Collinear3 ((p.1 : ℤ), (p.2 : ℤ)) ((q.1 : ℤ), (q.2 : ℤ)) ((r.1 : ℤ), (r.2 : ℤ))

/-- `a n`: the maximal number of points of the `n × n` grid with no three in a line. -/
noncomputable def a (n : ℕ) : ℕ := sSup {k | ∃ S : Finset (Fin n × Fin n), S.card = k ∧ NoThreeInLine S}

/-- The conjecture recorded in OEIS A272651: `a(n) < 2n` for all sufficiently large `n`. -/
theorem main : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a n < 2 * n := by
  sorry

end OMA.S_oeis_a272651
