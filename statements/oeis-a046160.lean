import Mathlib.Data.Int.Basic

/-!
# Bends of spheres centered off the equatorial plane in Soddy's bowl

Source: https://oeis.org/A046160 (Martin Fuller's conjecture, 28 March 2026)
Credit: @speech115

Use the three-dimensional Apollonian reflections on a Descartes configuration.
In the curvature-center matrix, replacing row i gives the sum of the other four
rows minus the old row (H. Chen, "Apollonian Ball Packings and Stacked Polytopes",
§2). Thus the bend b and the bend times the center's height b*z obey the same
linear rule. These two columns suffice to test the conjecture; a finite word
applied to both columns selects spheres from the same configuration.

The outer unit sphere has bend -1 and center at the origin. The two bend-2
spheres have centers at heights 1/2 and -1/2. Two adjacent equatorial bend-3
spheres complete the initial configuration.
-/

namespace OMA.S_oeis_a046160

abbrev Column := Fin 5 → ℤ

def reflect (c : Column) (i : Fin 5) : Column :=
  Function.update c i (c 0 + c 1 + c 2 + c 3 + c 4 - 2 * c i)

def columnAfter (c : Column) : List (Fin 5) → Column
  | [] => c
  | i :: w => reflect (columnAfter c w) i

def bends : Column := fun i => if i = 0 then -1 else if i = 1 ∨ i = 2 then 2 else 3

def weightedHeights : Column := fun i => if i = 1 then 1 else if i = 2 then -1 else 0

/-- Occurrence counts once even if other spheres of the same bend lie in the plane. -/
def occursOffPlane (b : ℤ) : Prop :=
  ∃ (w : List (Fin 5)) (i : Fin 5),
    columnAfter bends w i = b ∧ columnAfter weightedHeights w i ≠ 0

theorem main : ∀ b : ℤ, occursOffPlane b ↔
    0 < b ∧ b ≠ 3 ∧ (b % 3 = 0 ∨ b % 3 = 2) := by
  sorry

end OMA.S_oeis_a046160
