import Mathlib

/-!
# OEIS A391775: indecomposable integers in totally real quartic fields

[Source](https://oeis.org/A391775)

The open question asks whether infinitely many discriminants occur among totally
real quartic fields whose additively indecomposable totally positive integers are
all units.
-/

namespace OMA.S_oeis_a391775

/-- An algebraic integer is totally positive when every real embedding sends it to a
positive real number. -/
def TotallyPositive {K : Type*} [Field K] [NumberField K]
    (x : NumberField.RingOfIntegers K) : Prop :=
  ∀ σ : K →+* ℝ, 0 < σ (x : K)

/-- The discriminants counted in the sequence. -/
def HasQuarticField (D : ℤ) : Prop :=
  ∃ (K : Type) (field : Field K) (numberField : @NumberField K field),
    letI := field
    letI := numberField
    Module.finrank ℚ K = 4 ∧ NumberField.IsTotallyReal K ∧ NumberField.discr K = D ∧
      ∀ x : NumberField.RingOfIntegers K, TotallyPositive x →
        (¬ ∃ y z : NumberField.RingOfIntegers K,
          TotallyPositive y ∧ TotallyPositive z ∧ x = y + z) → IsUnit x

/-- The sequence contains infinitely many distinct discriminants. -/
theorem main : Set.Infinite {D : ℤ | HasQuarticField D} := by
  sorry

end OMA.S_oeis_a391775
