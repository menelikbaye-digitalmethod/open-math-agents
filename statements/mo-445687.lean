import Mathlib

/-!
# Seven-color island packing on the square lattice

Source: https://mathoverflow.net/questions/445687
Credit: @sjortiz

This states the explicit square-lattice question for the palette 1 through 7.
Component diameter and separation are measured in the ambient Manhattan metric.
-/

namespace OMA.S_mo_445687

abbrev Site := ℤ × ℤ

def gridDist (u v : Site) : ℕ :=
  (u.1 - v.1).natAbs + (u.2 - v.2).natAbs

/-- Sites are on the same island if they can be joined by same-color unit steps. -/
def SameIsland (color : Site → Fin 7) (u v : Site) : Prop :=
  Relation.ReflTransGen (fun x y => gridDist x y = 1 ∧ color x = color y) u v

theorem main :
    ∃ color : Site → Fin 7,
      ∀ u v : Site, color u = color v →
        (SameIsland color u v ∧ gridDist u v < (color u).val + 1) ∨
        (¬ SameIsland color u v ∧ (color u).val + 1 < gridDist u v) := by
  sorry

end OMA.S_mo_445687
