import Mathlib

/-!
# Minimum perimeter unnested polygon covers
An optimality certificate for the source problem: if a feasible unnested polygon
cover uses the two cheapest incident edges at each point, it is globally optimal,
even against all abstract cycle covers. Polygon covers are represented by orienting
each component. Orbits of one or two points are excluded. The objective uses
Euclidean length and the certificate applies independently of the nesting test.

Source: https://mathoverflow.net/questions/373478
Credit: @RGerhardt-Pressmind
-/

namespace OMA.S_mo_373478

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def cycleCover {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ v, p v ≠ v ∧ p.symm v ≠ v ∧ p v ≠ p.symm v

noncomputable def cost {n : ℕ} (x : Fin n → Plane) (p : Equiv.Perm (Fin n)) : ℝ :=
  ∑ v, dist (x v) (x (p v))

def twoCheapest {n : ℕ} (x : Fin n → Plane) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ v a b, a ≠ v → b ≠ v → a ≠ b →
    dist (x v) (x (p v)) + dist (x v) (x (p.symm v)) ≤ dist (x v) (x a) + dist (x v) (x b)

theorem main : ∀ {n : ℕ} (x : Fin n → Plane) (p q : Equiv.Perm (Fin n)),
    cycleCover p → twoCheapest x p → cycleCover q → cost x p ≤ cost x q := by
  sorry

end OMA.S_mo_373478
