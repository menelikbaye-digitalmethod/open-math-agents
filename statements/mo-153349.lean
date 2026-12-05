import Mathlib

namespace OMA.S_mo_153349

universe u v

/-- A public strategy may delay a hand once its owner knows their eye color.
The constant true strategy raises immediately, as in the original puzzle. -/
def raises {I : Type u} (willing : Ordinal.{v} → Set I → I → Prop)
    (day : Ordinal.{v}) (blue : Set I) (i : I) : Prop :=
  willing day blue i ∧ ∀ other : Set I, other.Nonempty →
    (∀ j, j ≠ i → (j ∈ other ↔ j ∈ blue)) →
    (∀ d, d < day → ∀ j, j ≠ i →
      (raises willing d other j ↔ raises willing d blue j)) →
    (i ∈ other ↔ i ∈ blue)
termination_by day

theorem main : ∀ (I : Type u) [Infinite I]
    (willing : Ordinal.{v} → Set I → I → Prop),
    ¬ ∃ (day : Ordinal.{v}) (i : I), raises willing day Set.univ i := by sorry

end OMA.S_mo_153349
