import Mathlib

/-!
# Moments of a linear transform of an uncorrelated random vector

Source: https://mathoverflow.net/questions/440706
Credit: @anthoctz

For each dimension p, let y = (Y_1, ..., Y_p) be a random vector whose coordinates have
mean 0 and variance 1, are pairwise uncorrelated, and have all moments bounded uniformly
in p, and let A_p be p × p matrices with uniformly bounded spectral norm. The question asks
whether every moment of every coordinate of A_p y is then bounded uniformly in p.

Answer: no. There are probability spaces, random vectors and matrices with all these
properties (here every coordinate has all moments finite and bounded by a constant
independent of p and of the coordinate, and every A_p has spectral norm at most a fixed
constant) such that the fourth moment of the first coordinate of A_p y is unbounded in p.
The spectral norm is Mathlib's l2 operator norm of matrices; coordinates are indexed by
Fin p, the first one being index 0.
-/

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

namespace OMA.S_mo_440706

theorem main :
    ∃ (Ω : ℕ → Type) (_ : ∀ p, MeasurableSpace (Ω p)) (μ : ∀ p, Measure (Ω p))
      (y : ∀ p, Fin p → Ω p → ℝ) (A : ∀ p, Matrix (Fin p) (Fin p) ℝ),
      (∀ p, IsProbabilityMeasure (μ p)) ∧
      (∀ p i (m : ℕ), Integrable (fun ω => y p i ω ^ m) (μ p)) ∧
      (∀ p i, ∫ ω, y p i ω ∂(μ p) = 0) ∧
      (∀ p i, ∫ ω, y p i ω ^ 2 ∂(μ p) = 1) ∧
      (∀ p i j, i ≠ j → ∫ ω, y p i ω * y p j ω ∂(μ p) = 0) ∧
      (∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, ∀ p i, ∫ ω, y p i ω ^ m ∂(μ p) ≤ C) ∧
      (∃ C : ℝ, ∀ p, ‖A p‖ ≤ C) ∧
      ∃ m : ℕ, 1 ≤ m ∧ ∃ i : ℕ, ¬ ∃ C : ℝ, ∀ p (hi : i < p),
        ∫ ω, (A p *ᵥ fun j => y p j ω) ⟨i, hi⟩ ^ m ∂(μ p) ≤ C := by
  sorry

end OMA.S_mo_440706
