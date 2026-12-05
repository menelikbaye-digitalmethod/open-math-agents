import Mathlib

open MeasureTheory TopologicalSpace

namespace OMA.S_mo_313507

/-- An ideal closed under countable unions whose members have Borel supersets in the ideal. -/
def IsSigmaIdealWithBorelBase {X : Type*} [TopologicalSpace X] (I : Set (Set X)) : Prop :=
  ∅ ∈ I ∧
  (∀ ⦃a b : Set X⦄, a ⊆ b → b ∈ I → a ∈ I) ∧
  (∀ s : ℕ → Set X, (∀ n, s n ∈ I) → (⋃ n, s n) ∈ I) ∧
  (∀ a ∈ I, ∃ b ∈ I, a ⊆ b ∧ @MeasurableSet X (borel X) b)

/-- MathOverflow 313507. Does a point-finite cover by members of a sigma
ideal with Borel base contain a subfamily whose union and complement
each meet every Borel set outside the ideal? -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] (I A : Set (Set X)),
      IsSigmaIdealWithBorelBase I →
      A ⊆ I →
      ⋃₀ A = Set.univ →
      (∀ x : X, {a : Set X | a ∈ A ∧ x ∈ a}.Finite) →
      ∃ B ⊆ A, ∀ s : Set X, @MeasurableSet X (borel X) s → s ∉ I →
        (s ∩ ⋃₀ B).Nonempty ∧ (s \ ⋃₀ B).Nonempty := by
  sorry

end OMA.S_mo_313507
