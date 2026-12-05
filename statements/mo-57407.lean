import Mathlib
/-! # Testing for a change in mean in a time series
Source: https://mathoverflow.net/questions/57407

An exact Gaussian test with known covariance matrix K (not necessarily diagonal).
Use the difference of the post- and pre-change averages. Calibrate the rejection
region R under d = 0; a lower tail tests for a decrease, two tails for a change.
-/
namespace OMA.S_mo_57407
open MeasureTheory ProbabilityTheory
abbrev Obs (m n : ℕ) := Fin m ⊕ Fin n
noncomputable def w {m n : ℕ} : Obs m n → ℝ := Sum.elim (fun _ => -(m : ℝ)⁻¹) (fun _ => (n : ℝ)⁻¹)
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m n : ℕ) (_ : 0 < m) (_ : 0 < n) (X : Ω → Obs m n → ℝ)
    (_ : HasGaussianLaw X P) (b d : ℝ) (K : Obs m n → Obs m n → ℝ)
    (_ : ∀ i : Fin m, (∫ ω, X ω (.inl i) ∂P) = b)
    (_ : ∀ j : Fin n, (∫ ω, X ω (.inr j) ∂P) = b + d)
    (_ : ∀ i j, covariance (fun ω => X ω i) (fun ω => X ω j) P = K i j)
    (R : Set ℝ) (_ : MeasurableSet R),
    P {ω | (∑ i, w i * X ω i) ∈ R} =
      gaussianReal d (∑ i, ∑ j, w i * (w j * K i j)).toNNReal R := by sorry
end OMA.S_mo_57407
