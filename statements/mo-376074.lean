import Mathlib

/-! # Variations on Gauss' trick
https://mathoverflow.net/questions/376074 -/

open MeasureTheory Set
open scoped BigOperators

namespace OMA.S_mo_376074

theorem main : ∀ (n : ℕ) (_ : 0 < n) (t : ℝ),
    let C : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Icc 0 1)
    let R : (Fin n → ℝ) → ℝ := fun x => Real.sqrt (∑ i, (x i)^2)
    let ν := Measure.map R (volume.restrict C)
    (∫ y in (0:ℝ)..t, Real.exp (-y^2)) ^ n =
      t^n * (∫ r in Icc 0 (Real.sqrt n), Real.exp (-t^2 * r^2) ∂ν) ∧
    (∫ y in (0:ℝ)..t, Real.exp (-y^2)) =
      t * Real.rpow (∫ r in Icc 0 (Real.sqrt n), Real.exp (-t^2 * r^2) ∂ν) (1 / (n:ℝ)) := by sorry

end OMA.S_mo_376074
