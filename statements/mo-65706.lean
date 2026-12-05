import Mathlib

/-! # Correcting bias in samples selected by a prediction
https://mathoverflow.net/questions/65706

A Bayesian correction with a known finite mixing distribution of true ticket
probabilities. Each bar independently has latent class `a` of mass `w a`,
ticket chance `p a`, and a conditionally independent Gaussian scan. The
right side is the full Bayes conditional mean count (marginalizing all
latent class assignments); the left only needs one local recalibration per
selected bar. Rankings may break ties arbitrarily.
-/
namespace OMA.S_mo_65706
open scoped BigOperators NNReal
open ProbabilityTheory

noncomputable def weight {m : ℕ} (w p : Fin m → ℝ) (v : ℝ≥0) (x : ℝ) (a : Fin m) : ℝ :=
  w a * gaussianPDFReal (p a) v x

noncomputable def corrected {m : ℕ} (w p : Fin m → ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  (∑ a, weight w p v x a * p a) / ∑ a, weight w p v x a

theorem main : ∀ (n m k : ℕ), 0 < k → k < n → 1 < m →
    ∀ (w p : Fin m → ℝ), (∀ a, 0 < w a) → (∑ a, w a) = 1 →
    (∀ a, p a ∈ Set.Icc (0 : ℝ) 1) → ∀ (v : ℝ≥0), v ≠ 0 →
    ∀ (x : Fin n → ℝ) (s : Finset (Fin n)), s.card = k →
    (∀ i ∈ s, ∀ j ∉ s, x j ≤ x i) →
    (∑ i ∈ s, corrected w p v (x i)) =
      (∑ z : Fin n → Fin m, (∏ i, weight w p v (x i) (z i)) * (∑ i ∈ s, p (z i))) /
      (∑ z : Fin n → Fin m, ∏ i, weight w p v (x i) (z i)) := by sorry
end OMA.S_mo_65706
