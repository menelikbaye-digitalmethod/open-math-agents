import Mathlib

/-!
# Counting orbits of the standard map

Source: https://mathoverflow.net/questions/304010

Use the torus convention from the source's definition of the standard map,
with both coordinates taken modulo `2 * π`. For a positive least period
`q`, each orbit consists of exactly `q` points, so infinitude of those
orbits is equivalent to infinitude of the points of least period `q`.
-/

namespace OMA.S_mo_304010

abbrev PhaseSpace := Real.Angle × Real.Angle

/-- Kick the momentum by `K sin θ`, then advance the angle by the new momentum. -/
noncomputable def standardMap (K : ℝ) (z : PhaseSpace) : PhaseSpace :=
  let momentum := z.2 + ((K * z.1.sin : ℝ) : Real.Angle)
  (z.1 + momentum, momentum)

theorem main :
    ∃ (K : ℝ) (q : ℕ), K ≠ 0 ∧ 0 < q ∧
      {z : PhaseSpace | Function.minimalPeriod (standardMap K) z = q}.Infinite := by
  sorry

end OMA.S_mo_304010
