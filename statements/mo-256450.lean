import Mathlib

/-!
# Shift invariant measurable selection theorem

Source: https://mathoverflow.net/questions/256450
Credit: @Aryan-Poonacha

Suppose that $F(\tau (x)) = \tau (F(x))$, where $\tau$ of a set is defined as the set of the shifted elements. Can we construct $f$ in such a way that $f\circ\tau = \tau\circ f$?
The input sequence space has the product measurable structure. The output
sequence space has the product topology and its Borel measurable structure.
The fibers are nonempty, as required for the selection in the question.
The question had no accepted answer on 2026-11-29 UTC.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_256450

/-- The backshift on bi-infinite sequences: `(shift x) n = x (n + 1)`. -/
def shift {α : Type*} (x : ℤ → α) : ℤ → α := fun n => x (n + 1)

theorem main : ¬ ∀ (X : Type) [MeasurableSpace X] (F : (ℤ → X) → Set (ℤ → ℝ)),
    (∀ x, (F x).Nonempty) →
    (∀ x, IsClosed (F x)) →
    (∀ O : Set (ℤ → ℝ), IsOpen O → MeasurableSet {x | (F x ∩ O).Nonempty}) →
    (∀ x, F (shift x) = shift '' (F x)) →
    ∃ f : (ℤ → X) → (ℤ → ℝ), Measurable f ∧ (∀ x, f x ∈ F x) ∧ f ∘ shift = shift ∘ f := by
  sorry

end OMA.S_mo_256450
