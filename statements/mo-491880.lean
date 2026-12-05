import Mathlib

/-!
# Proving measurability of a subset of R^2

Source: https://mathoverflow.net/questions/491880 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question: assume `A ⊆ R^2` is a subset such that every vertical section
`A_x := {y : (x, y) ∈ A}` is Borel, and for every Markov kernel `k` from `R` to `R` the map
`x -> k(x, A_x)` is Borel measurable. Is it true that `A` is necessarily Borel? Or at least, is it
Lebesgue-measurable? (A Markov kernel is a map `(x, B) -> k(x, B)`, `B` ranging over Borel subsets
of `R`, such that `k(x, ·)` is always a probability measure and `k(·, B)` is always measurable.)
The question has no answer on the source page.

`main` states the affirmative answer to the first question: `A` is Borel. A disproof would give a
non-Borel set with these two properties.

Formalization notes.
* `R^2` is `ℝ × ℝ` with its Borel sigma-algebra; Borel is `MeasurableSet`.
* Markov kernels are Mathlib's `ProbabilityTheory.Kernel ℝ ℝ` with `IsMarkovKernel`.
* The weaker question (Lebesgue measurability) and the variant with Radon measures are not
  formalized.
-/

namespace OMA.S_mo_491880

open ProbabilityTheory

/-- If all vertical sections of `A ⊆ ℝ²` are Borel and `x ↦ κ x (A_x)` is Borel measurable for
every Markov kernel `κ`, then `A` is Borel. -/
theorem main : ∀ A : Set (ℝ × ℝ), (∀ x : ℝ, MeasurableSet {y : ℝ | (x, y) ∈ A}) →
    (∀ κ : Kernel ℝ ℝ, IsMarkovKernel κ → Measurable fun x : ℝ => κ x {y : ℝ | (x, y) ∈ A}) →
    MeasurableSet A := by
  sorry

end OMA.S_mo_491880
