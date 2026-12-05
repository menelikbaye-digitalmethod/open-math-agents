import Mathlib

/-!
# Ergodicity and dense orbits

Source: https://mathoverflow.net/questions/270268 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question: consider a compact separable Hausdorff space `X` endowed with a finite Radon measure
`mu` of full support and a continuous measure-preserving ergodic transformation `T`. Is there a
dense orbit for the transformation? (The asker recalls that the result is well known when the
space is second countable, and that separable compact Hausdorff spaces need not be second
countable. The question has no answer on the source page.)

`main` states the affirmative answer; a disproof would answer no.

Formalization notes.
* `X` carries its Borel sigma-algebra. A finite Radon measure on a compact Hausdorff space is a
  finite Borel measure that is regular (`Measure.Regular`: outer regular, and inner regular on
  open sets with respect to compact sets).
* Full support: every nonempty open set has positive measure.
* `T` is continuous, and measure-preserving and ergodic for `mu` (Mathlib's `Ergodic T μ` includes
  measure preservation).
* The orbit of `x` is the forward orbit `{T^n x : n >= 0}`, since `T` is not assumed invertible.
-/

namespace OMA.S_mo_270268

open MeasureTheory

/-- A continuous ergodic measure-preserving map of a separable compact Hausdorff space, for a
finite Radon measure of full support, has a dense orbit. -/
theorem main : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] (T : X → X),
    (∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U) → Continuous T → Ergodic T μ →
    ∃ x : X, Dense (Set.range fun n : ℕ => T^[n] x) := by
  sorry

end OMA.S_mo_270268
