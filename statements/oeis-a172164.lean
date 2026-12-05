import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# OEIS A172164 · Differences of complete triangles in successive Theodorus turns

The angle contributed by the triangle with radial leg `√i` and outer leg 1 is
`arctan (1 / √i)`. For a positive turn number, A072895 gives the first index
at which the cumulative angle strictly exceeds that many full revolutions.
OEIS A172164 takes second differences of these crossing indices. The initial
index is zero, giving the listed initial difference `54 - 2*17 + 0 = 20`.

Sources: https://oeis.org/A172164 and https://oeis.org/A072895
-/

namespace OMA.S_oeis_a172164

/-- Angle swept out by the first `k` triangles, in radians. -/
noncomputable def swept (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, Real.arctan (1 / Real.sqrt ((i : ℝ) + 1))

/-- First triangle crossing the end of turn `j`, with the initial index zero. -/
noncomputable def crossing (j : ℕ) : ℕ :=
  if j = 0 then 0 else sInf {k : ℕ | 2 * Real.pi * j < swept k}

/-- Dumortier's conjecture on the four possible differences, with integer subtraction. -/
theorem main : ∀ j : ℕ,
    (crossing (j + 2) : ℤ) - 2 * crossing (j + 1) + crossing j ∈
      ({18, 19, 20, 21} : Finset ℤ) := by
  sorry

end OMA.S_oeis_a172164
