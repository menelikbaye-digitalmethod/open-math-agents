import Mathlib

open MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_278316

abbrev Point (d : ℕ) := Fin d → ℝ

noncomputable def coordinateDeriv {d : ℕ} (p : Point d → ℝ) (x : Point d)
    (j : Fin d) : ℝ :=
  fderiv ℝ p x (Pi.single j 1)

noncomputable def score {d : ℕ} (p : Point d → ℝ) (x : Point d) (j : Fin d) : ℝ :=
  coordinateDeriv p x j / p x

noncomputable def fieldDiv {d : ℕ} (g : Point d → Point d) (x : Point d) : ℝ :=
  ∑ j, (fderiv ℝ g x (Pi.single j 1)) j

noncomputable def symmetricDensity {d : ℕ} (m : Point d) (b : ℝ) (x : Point d) : ℝ :=
  Real.exp (-(∑ j, (x j)^2)/2) * Real.cosh ((∑ j, m j*x j)+b)

noncomputable def mixture {d n : ℕ} (w : Fin n → ℝ) (p : Fin n → Point d → ℝ)
    (x : Point d) : ℝ := ∑ i, w i * p i x

theorem main :
    (∀ (d : ℕ) (p : Point d → ℝ) (g : Point d → Point d),
      ContDiff ℝ 1 p → ContDiff ℝ 1 g → HasCompactSupport g → (∀ x, 0 < p x) →
      (∫ x, p x * (fieldDiv g x + ∑ j, score p x j * g x j)) = 0) ∧
    (∀ (d : ℕ) (m : Point d) (b : ℝ) (x : Point d) (j : Fin d),
      score (symmetricDensity m b) x j =
        -x j + m j * Real.tanh ((∑ i, m i*x i)+b)) ∧
    (∀ (d n : ℕ) (w : Fin n → ℝ) (p : Fin n → Point d → ℝ) (x : Point d),
      (∀ i, DifferentiableAt ℝ (p i) x) → (∀ i, 0 < p i x) → 0 < mixture w p x →
      ∀ j, score (mixture w p) x j =
        ∑ i, (w i * p i x / mixture w p x) * score (p i) x j) := by
  sorry

end OMA.S_mo_278316
