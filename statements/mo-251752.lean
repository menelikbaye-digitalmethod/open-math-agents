import Mathlib

namespace OMA.S_mo_251752

/-- Best describing a stochastic process in terms of others.
Source: https://mathoverflow.net/questions/251752

The loss is evaluated pathwise, at a nonnegative horizon, and the coefficients
are required to lie in the stated simplex. The explicit minimizing rule puts
all weight on any one other series, when there is one. With only one series the
sole coefficient is one. If the displayed representation is also imposed as an exact equality for a prescribed noise value, feasibility is not automatic. -/
theorem main :
    (∀ (k : ℕ) (j : Fin k) (X : Fin k → ℝ → ℝ) (t : ℝ),
      0 ≤ t →
      let L : (Fin k → ℝ) → ℝ := fun a =>
        ∫ s in (0 : ℝ)..t,
          (1 - ∑ i ∈ Finset.univ.erase j, a i) *
            ∑ i ∈ Finset.univ.erase j, (a i * X i s - X j s) ^ 2
      ∀ r : Fin k, (r ≠ j ∨ k = 1) →
        let a : Fin k → ℝ := fun i => if i = r then 1 else 0
        (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧ L a = 0 ∧
          ∀ b : Fin k → ℝ, (∀ i, 0 ≤ b i) → (∑ i, b i) = 1 → L a ≤ L b) ∧
    (∃ (X : Fin 2 → ℝ → ℝ) (ε : ℝ → ℝ) (t : ℝ) (j : Fin 2),
      0 < t ∧ (∀ i, Continuous (X i)) ∧ Continuous ε ∧
      ¬ ∃ a : Fin 2 → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
        X j t = (∑ i ∈ Finset.univ.erase j, a i * X i t) + a j * ε t) := by
  sorry

end OMA.S_mo_251752
