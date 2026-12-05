import Mathlib

/-! # The plane cut by grids
Source: https://mathoverflow.net/questions/48163 -/

open MeasureTheory Set
namespace OMA.S_mo_48163

/-- Coordinates of a displacement in the frame of a grid of angle `a`. -/
noncomputable def gridCoord (a : ℝ) (x : Fin 2 → ℝ) (j : Fin 2) : ℝ :=
  if j = 0 then Real.cos a * x 0 + Real.sin a * x 1
  else -Real.sin a * x 0 + Real.cos a * x 1

/-- Expected area of the origin's piece, conditional on arbitrary grid angles.
Offsets are independent uniform positions of the origin in the grids' unit squares.
The origin samples pieces by area rather than uniformly by cell count. -/
theorem main : ∀ (n : ℕ) (_ : 0 < n) (angle : Fin n → ℝ),
    (∫⁻ u : Fin n × Fin 2 → ℝ,
      volume {x : Fin 2 → ℝ | ∀ i : Fin n × Fin 2,
        u i + gridCoord (angle i.1) x i.2 ∈ Ico (0 : ℝ) 1}
      ∂Measure.pi (fun _ : Fin n × Fin 2 => volume.restrict (Ico (0 : ℝ) 1))) =
    ∫⁻ x : Fin 2 → ℝ, ∏ i : Fin n × Fin 2,
      ENNReal.ofReal (max 0 (1 - |gridCoord (angle i.1) x i.2|)) := by sorry
end OMA.S_mo_48163
