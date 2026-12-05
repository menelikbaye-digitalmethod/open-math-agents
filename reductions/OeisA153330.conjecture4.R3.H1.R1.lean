import OMAReductions.R_OeisA153330_conjecture4_R3

/-!
# Reduction OeisA153330.conjecture4.R3.H1.R1: nonnegative vs negative values

The parent is a finite-occurrence cancellation identity for every signed
stopping-time value whose absolute value is outside `{1, 3, 6, 16}`. That
family splits into the nonnegative values (H1) and the negative values (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_OeisA153330_conjecture4_R3_H1_R1

open OeisA153330 Finset

def H1 : Prop :=
  ∀ (value : ℤ), 0 ≤ value → value.natAbs ∉ ({1, 3, 6, 16} : Finset ℕ) →
    (∃ index, 0 < index ∧ a index = some value) → ∀ cutoff : ℕ,
    (∀ index > cutoff, a index ≠ some value ∧ a index ≠ some (-value)) →
    ((Icc 1 cutoff).filter fun index => a index = some value).card =
      ((Icc 1 cutoff).filter fun index => a index = some (-value)).card

def H2 : Prop :=
  ∀ (value : ℤ), value < 0 → value.natAbs ∉ ({1, 3, 6, 16} : Finset ℕ) →
    (∃ index, 0 < index ∧ a index = some value) → ∀ cutoff : ℕ,
    (∀ index > cutoff, a index ≠ some value ∧ a index ≠ some (-value)) →
    ((Icc 1 cutoff).filter fun index => a index = some value).card =
      ((Icc 1 cutoff).filter fun index => a index = some (-value)).card

theorem main : H1 → H2 → OMA.R_OeisA153330_conjecture4_R3.H1 := by
  intro hnn hneg value habs
  rcases le_or_gt 0 value with h | h
  · exact hnn value h habs
  · exact hneg value h habs

end OMA.R_OeisA153330_conjecture4_R3_H1_R1
