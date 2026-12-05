import Mathlib

/-!
# Time localization of the mixed drift norm

N. V. Krylov, *On time inhomogeneous stochastic Itô equations with drift in
L_{d+1}*, the mixed-norm identity and bound in the proof of Lemma 5.1.
https://arxiv.org/abs/2005.08831

For p ≥ q, the q-th power of the mixed norm integrates the spatial Lᵖ norm
to the q-th power over time. The localized quantity on (s,t) is the increment
of the accumulated integrals, and its square is bounded by the increment of
the squares. This bound controls drift moments on subintervals.
-/

namespace OMA.S_arxiv_2005_08831

open MeasureTheory Set
open scoped ENNReal

noncomputable def mixedPower {d : ℕ} (p q : ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (I : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ u in I, (∫⁻ x, (ENNReal.ofReal ‖b u x‖) ^ p) ^ (q / p)

theorem main : ∀ (d : ℕ) (p q : ℝ), 1 ≤ q → q ≤ p →
    ∀ (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), Measurable (Function.uncurry b) →
    ∀ (s t : ℝ), s < t → mixedPower p q b (Iio t) ≠ ⊤ →
    (mixedPower p q b (Ioo s t)).toReal =
      (mixedPower p q b (Iio t)).toReal - (mixedPower p q b (Iio s)).toReal ∧
    (mixedPower p q b (Ioo s t)).toReal ^ 2 ≤
      (mixedPower p q b (Iio t)).toReal ^ 2 - (mixedPower p q b (Iio s)).toReal ^ 2 := by
  sorry

end OMA.S_arxiv_2005_08831
