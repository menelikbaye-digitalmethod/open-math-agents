import Mathlib

/-! # Additivity of squared Schatten p-norm with respect to spatial partition
https://mathoverflow.net/questions/395075

We use the variational definition of the squared Schatten norm (p > 2):
supremize the pairing of the Gram operator with finite-rank positive tests
of Schatten conjugate-(p/2) norm at most one. The tests are given in spectral
coordinates, by an orthonormal family and nonnegative eigenvalues. Integrating
the Gram quadratic form over s gives precisely the form for the output cutoff.
-/
namespace OMA.S_mo_395075
open MeasureTheory
open scoped ENNReal NNReal
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
noncomputable abbrev H (d : ℕ) := Lp ℂ 2 (volume : Measure (Space d))

def IsHS {d : ℕ} (A : H d →L[ℂ] H d) : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (u : Fin n → H d), Orthonormal ℂ u → ∑ i, ‖A (u i)‖ ^ 2 ≤ C

noncomputable def schattenSq {d : ℕ} (p : ℝ) (A : H d →L[ℂ] H d) (s : Set (Space d)) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (u : Fin n → H d) (_ : Orthonormal ℂ u) (w : Fin n → ℝ≥0)
    (_ : ∑ i, (w i : ℝ) ^ (p / (p - 2)) ≤ 1),
      ∑ i, (w i : ℝ≥0∞) * ∫⁻ x in s, ‖A (u i) x‖ₑ ^ 2

theorem main : ∀ (d : ℕ), 0 < d → ∀ (A : H d →L[ℂ] H d), IsHS A → ∀ (p : ℝ), 2 < p →
    ∀ (s : Set (Space d)), MeasurableSet s →
      schattenSq p A Set.univ ≤ schattenSq p A s + schattenSq p A sᶜ := by sorry
end OMA.S_mo_395075
