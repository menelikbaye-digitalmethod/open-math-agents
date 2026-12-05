import Mathlib

open Set Topology

namespace OMA.S_mo_54348

/-- The normal-space variant explicitly proposed in MathOverflow 54348.
One quotient is already injective on an open neighbourhood of each point,
but no finite family of the quotients separates all points. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T4Space X], ¬ IsCompact (univ : Set X) →
      ∃ (I : Type) (Q : I → Type) (top : ∀ i, TopologicalSpace (Q i))
        (_ : ∀ i, @T4Space (Q i) (top i)) (q : ∀ i, X → Q i),
        (∀ i, IsQuotientMap (q i)) ∧
        Function.Injective (fun x i => q i x) ∧
        (∀ x, ∃ (i : I) (V : Set X), IsOpen V ∧ x ∈ V ∧ InjOn (q i) V) ∧
        ∀ s : Finset I, ¬ Function.Injective (fun x (i : s) => q i x) := by
  sorry

end OMA.S_mo_54348
