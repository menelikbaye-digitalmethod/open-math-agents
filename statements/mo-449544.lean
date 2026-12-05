import Mathlib

/-!
# Real-isability of a (relatively small) subconfiguration of the Klein configuration

Source: https://mathoverflow.net/questions/449544
Credit: Sudharsan Rajendiran

The asker considers the configuration of 15 lines and 31 points in the complex projective plane
given by the lines x = 0, y = 0, z = 0, y = u x, z = u y, z = u x for u ∈ {1, -1, i, -i}, together
with all their pairwise intersection points (12 double points, 16 triple points, 3 sixfold
points). The asker asks whether this configuration can be realized over the reals and, after
several failed attempts, writes that they became increasingly convinced that no real
realization is possible. We state that direction: the configuration is not realizable in the real
projective plane.

Formalisation conventions:
* A line a x + b y + c z = 0 of a projective plane is given by its coefficient vector (a, b, c)
  (Fin 3 → field). The complex model is the family Lc below.
* A real realization is a family of 15 pairwise distinct real lines (pairwise linearly
  independent coefficient vectors) with exactly the same concurrent triples as the complex model:
  lines i, j, k pass through a common point iff the determinant of their coefficient vectors
  vanishes. Since the points of the configuration are exactly the intersection points of its
  lines, having the same concurrent triples is the same as realizing the configuration (same
  points, same incidences, no extra coincidences).
* The asker also mentions real projective 3-space; that version reduces to the plane one by
  taking the plane configuration through the common point, so we state the plane version.
-/

namespace OMA.S_mo_449544

/-- The four values 1, -1, i, -i. -/
def uu : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]

/-- The complex model: lines 0, 1, 2 are x = 0, y = 0, z = 0; lines 3 + m, 7 + m, 11 + m are
y = u x, z = u y, z = u x with u = uu m. -/
def Lc : Fin 15 → Fin 3 → ℂ := fun i =>
  if i.val = 0 then ![1, 0, 0]
  else if i.val = 1 then ![0, 1, 0]
  else if i.val = 2 then ![0, 0, 1]
  else if i.val < 7 then ![-uu ⟨(i.val - 3) % 4, Nat.mod_lt _ (by norm_num)⟩, 1, 0]
  else if i.val < 11 then ![0, -uu ⟨(i.val - 7) % 4, Nat.mod_lt _ (by norm_num)⟩, 1]
  else ![-uu ⟨(i.val - 11) % 4, Nat.mod_lt _ (by norm_num)⟩, 0, 1]

theorem main :
    ¬ ∃ l : Fin 15 → Fin 3 → ℝ,
      (∀ i j : Fin 15, i ≠ j → LinearIndependent ℝ ![l i, l j]) ∧
      (∀ i j k : Fin 15,
        (Matrix.of ![l i, l j, l k]).det = 0 ↔ (Matrix.of ![Lc i, Lc j, Lc k]).det = 0) := by
  sorry

end OMA.S_mo_449544
