import Mathlib
/-! # Moment Sequence in l²
https://mathoverflow.net/questions/226453

Write the finite complex measure as `w dν` (one can take ν to be its total variation and w its polar density). The criterion is uniform boundedness of truncated kernel energies. -/
namespace OMA.S_mo_226453
open MeasureTheory
abbrev I := Set.Icc (-1 : ℝ) 1
noncomputable def moment (ν : Measure I) (w : I → ℂ) (k : ℕ) := ∫ x, ((x.val : ℂ)^k * w x) ∂ν
noncomputable def kernel (n : ℕ) (x y : I) : ℂ :=
  let q : ℂ := (x.val : ℂ) * (y.val : ℂ)
  if q = 1 then n else (q^n - 1)/(q-1)
theorem main : ∀ (ν : Measure I) [IsFiniteMeasure ν] (w : I → ℂ), Integrable w ν →
  (Summable (fun k => ‖moment ν w k‖^2) ↔ ∃ B : ℝ, ∀ n : ℕ,
    (∫ x, (∫ y, kernel n x y * w x * (starRingEnd ℂ) (w y) ∂ν) ∂ν).re ≤ B) := by sorry
end OMA.S_mo_226453
