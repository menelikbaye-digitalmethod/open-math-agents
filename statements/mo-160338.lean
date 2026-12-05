import Mathlib

/-!
# Is the range of a (nonnegative or signed) measure a closed set?

Source: https://mathoverflow.net/questions/160338

Formalisation notes.
* The question recalls that Halmos showed the range of a non-negative finite
  measure is closed, and asks first whether this stays true for non-negative,
  possibly infinite, measures. That first question is formalised here.
* A measure is a Mathlib `MeasureTheory.Measure` on a measurable space (a
  type with a sigma-algebra), with values in [0, ∞] (`ENNReal`). Its range is
  the set of values μ A for A measurable, taken as a subset of [0, ∞] with its
  usual (order) topology. Closedness there is equivalent to closedness of the
  finite values in the real line: if the finite values are unbounded, then a
  countable union of sets of measure at least n, for every n, has measure ∞,
  so ∞ is in the range.
* The second question, about signed measures and whether this can be shown
  without the Hahn decomposition theorem, is left out.
-/

namespace OMA.S_mo_160338

theorem main :
    ∀ (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α),
      IsClosed {x : ENNReal | ∃ A : Set α, MeasurableSet A ∧ μ A = x} := by
  sorry

end OMA.S_mo_160338
