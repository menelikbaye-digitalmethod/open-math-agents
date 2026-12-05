import Mathlib

namespace OMA.S_mo_280422

open MeasureTheory

abbrev Point := ℝ × ℝ

noncomputable def square : Measure Point :=
  let axis := volume.restrict (Set.Icc (0 : ℝ) 1)
  axis.prod axis

noncomputable def distance (x y : Point) : ℝ :=
  Real.sqrt ((x.1 - y.1)^2 + (x.2 - y.2)^2)

noncomputable def nearest {n : ℕ} (red : Point) (blue : Fin (n+1) → Point) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => distance red (blue i)

theorem main : ∀ n : ℕ,
    (∫⁻ red, ∫⁻ blue : Fin (n+1) → Point, ENNReal.ofReal (nearest red blue)
      ∂Measure.pi (fun _ => square) ∂square) =
    ∫⁻ red, ∫⁻ r in Set.Ioi (0 : ℝ),
      (1 - square {y | distance red y ≤ r})^(n+1) ∂volume ∂square := by
  sorry

end OMA.S_mo_280422
