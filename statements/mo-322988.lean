import Mathlib

/-!
# Toeplitz covariance matrices for sliding windows

Source: https://mathoverflow.net/questions/322988
Credit: @harryxo

The source compares the covariance matrix of three successive real random variables
at times (t) and (t+1). It asks whether the overlap forces the matrix to
be Toeplitz for it to be a valid covariance matrix.

The theorem verifies the overlap argument when the entire window matrix is
independent of its starting time. It also gives a process with identical
one-time laws, a common positive variance and a non-Toeplitz window.

Formalization notes:
* Time is integer-valued and the three offsets are 0, 1 and 2.
* The entries are covariances because the displayed matrix uses the variance
  on its diagonal. Square integrability makes each entry well-defined.
* The comments clarify that the example should be first-order stationary.
  Equality of the pushforward probability measures expresses this condition.
* Toeplitz means equality of any entries with the same row minus column index.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_322988

noncomputable def windowCovariance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℤ → Ω → ℝ) (t : ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => covariance (X (t + (i.val : ℤ))) (X (t + (j.val : ℤ))) μ

def Toeplitz (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ i j k l : Fin 3, (i.val : ℤ) - j.val = (k.val : ℤ) - l.val → M i j = M k l

theorem main :
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℤ → Ω → ℝ),
      IsProbabilityMeasure μ → (∀ t, MemLp (X t) 2 μ) →
      (∀ t, windowCovariance μ X t = windowCovariance μ X 0) →
      Toeplitz (windowCovariance μ X 0)) ∧
    (∃ (Ω : Type) (m : MeasurableSpace Ω), letI := m
      ∃ (μ : Measure Ω) (X : ℤ → Ω → ℝ) (v : ℝ),
        IsProbabilityMeasure μ ∧ 0 < v ∧
        (∀ t, MemLp (X t) 2 μ ∧ covariance (X t) (X t) μ = v ∧
          μ.map (X t) = μ.map (X 0)) ∧
        ¬ Toeplitz (windowCovariance μ X 0)) := by
  sorry

end OMA.S_mo_322988
