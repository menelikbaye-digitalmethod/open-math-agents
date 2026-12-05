import Mathlib

/-!
# Boundary of an open, bounded and convex set in ℝⁿ
Source: https://mathoverflow.net/questions/169237
Credit: @Aryan-Poonacha
My question is, weather $\partial U$ itself is contained in a countable union of $C^1$ manifolds?

No. In a comment on 2014-06-08, fedja gave the planar dense-corner
counterexample and Baire category argument. Only the Lean formalization is
this submission's own. The question and displayed comments were read on
2026-11-29 UTC. There was no accepted answer. There are no further asks.

The rectifiability statement fixes the covering dimension at n−1.
An embedded C¹ hypersurface is expressed locally as the zero set of a regular C¹ scalar function.
-/

namespace OMA.S_mo_169237

theorem main :
    ¬ (∀ (n : ℕ) (U : Set (Fin n → ℝ)),
      IsOpen U → Bornology.IsBounded U → Convex ℝ U →
      ∃ M : ℕ → Set (Fin n → ℝ),
        (∀ (i : ℕ) (p : Fin n → ℝ), p ∈ M i →
          ∃ (V : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ),
            IsOpen V ∧ p ∈ V ∧ ContDiffOn ℝ 1 g V ∧
            (∀ z ∈ V, fderiv ℝ g z ≠ 0) ∧
            (∀ z ∈ V, z ∈ M i ↔ g z = 0)) ∧
        frontier U ⊆ ⋃ i, M i) := by
  sorry

end OMA.S_mo_169237
