import Mathlib
/-! # Hartle-Hawking state as a universal maximum entropy weight on the observer algebra
https://mathoverflow.net/questions/472503

Counterexample to the algebraic implication from a normalizable maximum entropy reference to type II. On the finite diagonal von Neumann algebra `ι → ℂ` states are probability vectors; the counting trace gives Shannon entropy. Type II algebras cannot contain a minimal projection.
-/
namespace OMA.S_mo_472503
noncomputable def state {ι : Type*} [Fintype ι] (p : ι → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
noncomputable def H {ι : Type*} [Fintype ι] (p : ι → ℝ) := -∑ i, p i * Real.log (p i)
noncomputable def D {ι : Type*} [Fintype ι] (p q : ι → ℝ) := ∑ i, p i * Real.log (p i / q i)
noncomputable def proj {ι : Type*} (e : ι → ℂ) := star e = e ∧ e * e = e

theorem main : ∀ (ι : Type) [Fintype ι] [Nonempty ι], ∃ u : ι → ℝ, state u ∧ (∀ i, 0 < u i) ∧ (∀ p, state p → H p ≤ H u ∧ H p - H u = -D p u) ∧ ∃ e : ι → ℂ, proj e ∧ e ≠ 0 ∧ ∀ f, proj f → f * e = f → f = 0 ∨ f = e := by sorry
end OMA.S_mo_472503
