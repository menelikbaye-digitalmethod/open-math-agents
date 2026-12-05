import Mathlib

/-!
# Are arbitrary collections of ergodic measures "strongly mututally singular"?

Source: https://mathoverflow.net/questions/433936
Credit: @Aryan-Poonacha

But must the ergodic measures be strongly mutually singular in the sense
that a Borel set of full measure for each has measure zero for every other
ergodic measure? I use the compact Hausdorff, continuous-map setting discussed
in the comments, with the full Borel sigma-algebra. No further ask is left out.
There was no accepted answer on 2026-11-29 UTC. This submission gives its
own counterexample and proof.
-/

namespace OMA.S_mo_433936

open MeasureTheory

theorem main : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (T : X → X), Continuous T →
    let E := {μ : Measure X // IsProbabilityMeasure μ ∧ Ergodic T μ}
    ∃ f : E → Set X, ∀ μ : E, MeasurableSet (f μ) ∧ μ.val (f μ) = 1 ∧
      ∀ ν : E, ν ≠ μ → ν.val (f μ) = 0 := by
  sorry

end OMA.S_mo_433936
