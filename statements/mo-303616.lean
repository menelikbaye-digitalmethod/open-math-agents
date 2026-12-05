import Mathlib

/-! # Conditions for periodic orbits of nonvanishing torus fields
https://mathoverflow.net/questions/303616

Use lifted coordinates on the flat torus. A returning trajectory is a solution
whose endpoints differ by a lattice vector. An irrational closed form
with a periodic exact correction annihilating the field obstructs return if the
field is positively transverse to the vertical circles.
-/
namespace OMA.S_mo_303616
open scoped ContDiff
abbrev Plane := ℝ × ℝ

def LatticePeriodic {E : Type} (f : Plane → E) : Prop :=
  ∀ (p : Plane) (m n : ℤ), f (p.1 + m, p.2 + n) = f p

structure TorusField where
  v : Plane → Plane
  smooth : ContDiff ℝ ∞ v
  descends : LatticePeriodic v
  regular : ∀ p, v p ≠ 0

def HasPeriodicOrbit (Z : TorusField) : Prop :=
  ∃ (c : ℝ → Plane) (T : ℝ) (m n : ℤ), 0 < T ∧
    (∀ t, HasDerivAt c (Z.v (c t)) t) ∧
    c T = ((c 0).1 + m, (c 0).2 + n)

theorem main : ∀ (Z : TorusField) (a : ℝ) (u : Plane → ℝ),
    Irrational a → Differentiable ℝ u → LatticePeriodic u →
    (∀ p, 0 < (Z.v p).1) →
    (∀ p, (Z.v p).2 - a * (Z.v p).1 = fderiv ℝ u p (Z.v p)) →
    ¬ HasPeriodicOrbit Z := by sorry
end OMA.S_mo_303616
