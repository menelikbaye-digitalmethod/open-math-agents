import Mathlib

/-!
# Boundary integral of the exterior Robin test function

Meiirkhan B. Borikhanov and Berikbol T. Torebek,
*On inhomogeneous exterior Robin problems with critical nonlinearities*, Lemma 3.2.
https://arxiv.org/abs/2303.14563

On the unit sphere the harmonic weight in the test function is constant.
The time integral on the support of the cutoff then gives the stated coefficient.
The identity holds for every boundary measure, including the surface measure,
and every profile in the spatial cutoff.
-/

open MeasureTheory

namespace OMA.S_arxiv_2303_14563

abbrev Boundary (N : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1

noncomputable def cutoff {N : ℕ} (R k : ℝ) (Ψ : ℝ → ℝ) (x : Boundary N) : ℝ :=
  Ψ (Real.log (‖x.1‖ / Real.sqrt R) / Real.log (Real.sqrt R)) ^ k

noncomputable def harmonicWeight {N : ℕ} (α : ℝ) (x : Boundary N) : ℝ :=
  ((N : ℝ) - 2 + α) / α - ‖x.1‖ ^ (2 - (N : ℝ))

theorem main : ∀ (N : ℕ) (_hN : 3 ≤ N) (α T R l k : ℝ) (hα : 0 < α)
    (hT : 0 < T) (_hR : 1 < R) (hl : -1 < l) (Ψ : ℝ → ℝ)
    (σ : Measure (Boundary N)) (f : Boundary N → ℝ) (_hf : Integrable f σ),
    (∫ t in (0 : ℝ)..T, ∫ x, f x *
      ((1 - t / T) ^ l * (harmonicWeight α x * cutoff R k Ψ x)) ∂σ) =
    (((N : ℝ) - 2) / (α * (l + 1))) * T * (∫ x, f x * cutoff R k Ψ x ∂σ) := by
  sorry

end OMA.S_arxiv_2303_14563
