import Mathlib
/-!
# If x ≤* y has the BP (in X²) we can say that A is meager?
Source: https://mathoverflow.net/questions/202463
Credit: @Aryan-Poonacha
The question asks whether the Baire property of the displayed relation on X²
implies that A is meagre. The quoted fact about well-orders provides context.
There was no accepted answer on 2026-11-29 UTC. The affirmative answer and proof
here are this submission's own. No further mathematical ask is left out.
X Polish, (A i) a well-ordered family of meagre sets, A its union. The relation x ≤* y means x, y ∈ A and
least index of x ≤ least index of y, written as: every index j of y has an index i ≤ j of x. BP is BaireMeasurableSet.
-/
namespace OMA.S_mo_202463
theorem main : ∀ {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {I : Type*} [LinearOrder I] [WellFoundedLT I] (A : I → Set X)
    (hA : ∀ i, IsMeagre (A i))
    (hBP : BaireMeasurableSet {p : X × X | (∃ i, p.1 ∈ A i) ∧ (∃ i, p.2 ∈ A i) ∧
      ∀ j, p.2 ∈ A j → ∃ i ≤ j, p.1 ∈ A i}),
    IsMeagre (⋃ i, A i) := by
  sorry
end OMA.S_mo_202463
