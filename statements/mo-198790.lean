import Mathlib

/-!
# Gaussian coordinates from uniform cubes

Source: https://mathoverflow.net/questions/198790

A continuous readout of a compact polytope has compact support,
which rules out an exact standard Gaussian coordinate. A normalized
sum of independent uniform coordinates has a Gaussian limit.
Taking a fixed number of disjoint coordinate blocks gives the
independent Gaussian coordinates used to construct a fixed-size
GUE matrix.
-/

namespace OMA.S_mo_198790

open MeasureTheory ProbabilityTheory Set Filter

noncomputable def uniformCoordinate : Measure ℝ :=
  uniformOn (Icc (-Real.sqrt 3) (Real.sqrt 3))

noncomputable def cubeLaw (d n : ℕ) : Measure (Fin d × Fin n → ℝ) :=
  Measure.pi (fun _ => uniformCoordinate)

noncomputable def blockSums (d n : ℕ) (x : Fin d × Fin n → ℝ) : Fin d → ℝ :=
  fun i => (∑ j : Fin n, x (i, j)) / Real.sqrt (n : ℝ)

noncomputable def gaussianVector (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

theorem main :
    (∀ (m : ℕ) (K : Set (Fin m → ℝ)) (μ : Measure (Fin m → ℝ))
      (f : (Fin m → ℝ) → ℝ), IsCompact K → μ Kᶜ = 0 → Continuous f →
      Measure.map f μ ≠ gaussianReal 0 1) ∧
    (∀ d : ℕ, ∀ f : BoundedContinuousFunction (Fin d → ℝ) ℝ,
      Tendsto (fun n : ℕ => ∫ x, f (blockSums d n x) ∂cubeLaw d n)
        atTop (nhds (∫ x, f x ∂gaussianVector d))) := by
  sorry

end OMA.S_mo_198790
