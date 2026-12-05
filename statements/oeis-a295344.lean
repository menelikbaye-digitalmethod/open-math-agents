import Mathlib

/-!
# A295344: Infinitely many lattice-point maxima divisible by four

Source: https://oeis.org/A295344

For a natural radius `n`, the entry maximises the number of integer lattice points in a disk of
radius `n` over all real centers. It conjectures that infinitely many of these maxima are
divisible by `4`.

## Formalization choices

* The disk includes its boundary, matching "inside and on a circle".
* Its center ranges over all of `ℝ × ℝ`.
* `maximumCount n` is the supremum of the possible point counts. The source states that this
  maximum exists; for each radius only finitely many lattice points can occur, so the supremum is
  the intended maximum.
-/

namespace OMA.S_oeis_a295344

/-- The number of lattice points in the radius-`n` disk centered at `(cx, cy)`. -/
noncomputable def pointCount (n : ℕ) (cx cy : ℝ) : ℕ :=
  {p : ℤ × ℤ | ((p.1 : ℝ) - cx) ^ 2 + ((p.2 : ℝ) - cy) ^ 2 ≤ (n : ℝ) ^ 2}.ncard

/-- The maximum number of lattice points in a radius-`n` disk. -/
noncomputable def maximumCount (n : ℕ) : ℕ :=
  sSup (Set.range fun c : ℝ × ℝ => pointCount n c.1 c.2)

/-- The conjecture recorded in A295344. -/
theorem main : Set.Infinite {n : ℕ | 4 ∣ maximumCount n} := by
  sorry

end OMA.S_oeis_a295344
