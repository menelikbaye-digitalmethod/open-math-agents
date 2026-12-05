import Mathlib

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace OMA.S_mo_389658

noncomputable def componentMean (t s : ℝ≥0) (y : ℝ) : ℝ :=
  (t : ℝ) * y / ((t : ℝ) + s)

noncomputable def componentVar (t s : ℝ≥0) : ℝ≥0 :=
  t*s/(t+s)

noncomputable def evidence {n : ℕ} (t : Fin n → ℝ≥0) (w : Fin n → ℝ) (s : ℝ≥0)
    (y : ℝ) : ℝ :=
  ∑ i, w i * gaussianPDFReal 0 (t i+s) y

noncomputable def hyperWeight {n : ℕ} (t : Fin n → ℝ≥0) (w : Fin n → ℝ) (s : ℝ≥0)
    (y : ℝ) (i : Fin n) : ℝ :=
  w i * gaussianPDFReal 0 (t i+s) y / evidence t w s y

noncomputable def posteriorDensity {n : ℕ} (t : Fin n → ℝ≥0) (w : Fin n → ℝ) (s : ℝ≥0)
    (y x : ℝ) : ℝ :=
  (∑ i, w i * gaussianPDFReal 0 (t i) x * gaussianPDFReal 0 s (y-x)) / evidence t w s y

theorem main :
    (∀ (t s : ℝ≥0) (x y : ℝ), 0 < t → 0 < s →
      gaussianPDFReal 0 t x * gaussianPDFReal 0 s (y-x) =
        gaussianPDFReal 0 (t+s) y * gaussianPDFReal (componentMean t s y) (componentVar t s) x) ∧
    (∀ (n : ℕ) (t : Fin n → ℝ≥0) (w : Fin n → ℝ) (s : ℝ≥0) (y : ℝ),
      (∀ i, 0 < t i) → (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → 0 < s →
      0 < evidence t w s y ∧
      (∀ i, 0 ≤ hyperWeight t w s y i) ∧ (∑ i, hyperWeight t w s y i) = 1 ∧
      (∀ x, posteriorDensity t w s y x =
        ∑ i, hyperWeight t w s y i * gaussianPDFReal (componentMean (t i) s y) (componentVar (t i) s) x) ∧
      (∫ x, posteriorDensity t w s y x) = 1) ∧
    (∀ (n : ℕ) (w m v : Fin n → ℝ), (∑ i, w i) = 1 →
      let μ := ∑ i, w i*m i;
      (∑ i, w i*(v i+(m i)^2)) - μ^2 =
        (∑ i, w i*v i) + ∑ i, w i*(m i-μ)^2) ∧
    (∀ (t₁ t₂ s : ℝ≥0) (q : ℝ), 0 < t₁ → t₁ < t₂ → 0 < s → q < 1 →
      gaussianPDFReal 0 (t₂+s) 0 < gaussianPDFReal 0 (t₁+s) 0 ∧
      (componentVar t₁ s : ℝ) <
        q*(componentVar t₁ s : ℝ) + (1-q)*(componentVar t₂ s : ℝ)) := by
  sorry

end OMA.S_mo_389658
