import Mathlib

/-!
# Convergence to the probability generating function of a Poisson process

Source: https://mathoverflow.net/questions/311809
Credit: @CydeWeys

Formalisation choices.
* `μ` is a Radon (regular Borel) measure on a topological space `X`, modeled as
  `Measure.Regular μ` with `[BorelSpace X]`.
* `A : Set X` is assumed to have finite measure (`μ A < ∞`), matching the boundedness
  assumption needed for the Poisson probability generating function `exp (-(1 - z) * μ(A))`.
* For each `n : ℕ`, the disjoint decomposition `A = ⋃_{i=1}^{k_n} A_{n,i}` is represented by a
  measurable finite family `P n : Fin (k n) → Set X` of pairwise disjoint sets with
  `⋃ i, P n i = A`.
* The condition `μ(A_{n,i}) → 0` is formalized uniformly in `i` as
  `∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ i, (μ (P n i)).toReal < ε`.
* The parameter `z : ℝ` ranges over all real numbers (covering in particular `[0, 1]`).
-/

namespace OMA.S_mo_311809

open Filter MeasureTheory
open scoped ENNReal Topology

/-- For a Radon measure `μ` on `X`, a finite-measure set `A`, and finite measurable partitions
`P n : Fin (k n) → Set X` of `A` with vanishing mesh measure `max_i μ(P n i) → 0`, the products
`∏ i, (z + (1 - z) * exp (-μ (P n i)))` converge to `exp (-(1 - z) * μ A)`. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X) [Measure.Regular μ] (A : Set X),
      μ A < ∞ →
      ∀ (k : ℕ → ℕ) (P : ∀ n, Fin (k n) → Set X),
        (∀ n i, MeasurableSet (P n i)) →
        (∀ n, Pairwise (fun i j => Disjoint (P n i) (P n j))) →
        (∀ n, ⋃ i, P n i = A) →
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ i : Fin (k n), (μ (P n i)).toReal < ε) →
        ∀ z : ℝ,
          Tendsto
            (fun n => ∏ i : Fin (k n), (z + (1 - z) * Real.exp (-(μ (P n i)).toReal)))
            atTop
            (𝓝 (Real.exp (-(1 - z) * (μ A).toReal))) := by
  sorry

end OMA.S_mo_311809
