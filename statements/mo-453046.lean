import Mathlib

/-!
# Best way to hang a lampshade

Source: https://mathoverflow.net/questions/453046
Credit: @Aryan-Poonacha

The question asks: ‘is there a unique plane P minimizing the distance to C, or can there be several?’
The author accepts any of the three distances. I answer for the maximum distance and omit the two
integral distances. I parametrize a simple closed curve by an injection from the perimeter of a square.
There was no accepted answer on 2026-11-29 UTC. The answer and proof here are this submission’s own.
-/

namespace OMA.S_mo_453046

abbrev Perimeter := {p : ℝ × ℝ // max |p.1| |p.2| = 1}

/-- Euclidean distance to the affine plane with unit normal n and offset b. -/
def planeDist (n : Fin 3 → ℝ) (b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  |(∑ i, n i * x i) - b|

/-- Both distinct coordinate planes x = 0 and y = 0 attain the global minimum 1. -/
theorem main : ∃ C : Perimeter → Fin 3 → ℝ, Continuous C ∧ Function.Injective C ∧
    IsGreatest (Set.range (fun p => |C p 0|)) 1 ∧
    IsGreatest (Set.range (fun p => |C p 1|)) 1 ∧
    ∀ (n : Fin 3 → ℝ) (b : ℝ), (∑ i, (n i)^2) = 1 →
      ∃ p, 1 ≤ planeDist n b (C p) := by
  sorry

end OMA.S_mo_453046
