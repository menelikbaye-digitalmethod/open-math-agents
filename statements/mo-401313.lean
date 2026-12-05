import Mathlib

/-! # The distribution of eigenvalues of linear combinations of random unitary matrices
Source: https://mathoverflow.net/questions/401313

Counterexample to the uniform disk observation with fixed r = 2 and growing dimension.
Unitaries are complex linear isometric equivalences of Euclidean space. Count roots
with algebraic multiplicity. On the concentric disk of radius t the predicted area
fraction is t²/(‖a‖²+‖b‖²). For unequal coefficient magnitudes this test fails
in probability, regardless of the joint law (in particular for independent Haar draws).
-/
namespace OMA.S_mo_401313
open MeasureTheory Filter
abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin (n+1))
abbrev U (n : ℕ) := E n ≃ₗᵢ[ℂ] E n
noncomputable def fraction {n : ℕ} (a b : ℂ) (u v : U n) (t : ℝ) : ℝ :=
  let A := a • u.toLinearEquiv.toLinearMap + b • v.toLinearEquiv.toLinearMap
  ((A.charpoly.roots.filter (fun z => ‖z‖ < t)).card : ℝ) / (n+1)

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a b : ℂ) (hb : b ≠ 0) (hab : ‖b‖ < ‖a‖) (t : ℝ) (ht : 0 < t) (hgap : t < ‖a‖ - ‖b‖)
    (u v : (n : ℕ) → Ω → U n),
    let q := t^2 / (‖a‖^2 + ‖b‖^2)
    ¬ Tendsto (fun n => μ {ω | q / 2 < |fraction a b (u n ω) (v n ω) t - q|}) atTop (nhds 0) := by
  sorry
end OMA.S_mo_401313
