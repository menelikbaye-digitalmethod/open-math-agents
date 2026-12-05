import OMAReductions.R_OeisA153330_conjecture4_R3

/-!
# Reduction OeisA153330.conjecture4.R3.H2.R1: nonnegative vs negative values

The parent is the infinite-occurrence branching-error bound for every signed
stopping-time value whose absolute value is outside `{1, 3, 6, 16}`. That
family splits into the nonnegative values (H1) and the negative values (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_OeisA153330_conjecture4_R3_H2_R1

open OeisA153330 Finset Filter
open scoped Topology

def H1 : Prop :=
  ∀ (value : ℤ), 0 ≤ value → value.natAbs ∉ ({1, 3, 6, 16} : Finset ℕ) →
    (∃ index, 0 < index ∧ a index = some value) →
    (∀ cutoff : ℕ, ∃ index > cutoff, a index = some value ∨ a index = some (-value)) →
    let score := fun index : ℕ => (if a index = some value then (1 : ℝ) else 0) -
      (if a index = some (-value) then (1 : ℝ) else 0)
    let count := fun (sign : ℤ) (limit : ℕ) =>
      (((Icc 1 limit).filter fun index => a index = some sign).card : ℝ)
    let mass := fun limit : ℕ => count value limit + count (-value) limit
    let branching := fun index : ℕ => collatzSteps index ≠ collatzSteps (index + 1) ∧
      a (2 * index) ≠ some 0 ∧ a (2 * index + 1) ≠ some 0
    ∀ tolerance : ℝ, 0 < tolerance → ∀ᶠ limit : ℕ in atTop, ∀ offset : Fin 2,
      |(∑ index ∈ (Icc 1 limit).filter branching,
          (score (2 * index) + score (2 * index + 1) - score index)) +
        (if offset.val = 0 then 0 else score (2 * limit + 2))| ≤
        tolerance * (mass (2 * limit + 1 + offset.val) - mass limit)

def H2 : Prop :=
  ∀ (value : ℤ), value < 0 → value.natAbs ∉ ({1, 3, 6, 16} : Finset ℕ) →
    (∃ index, 0 < index ∧ a index = some value) →
    (∀ cutoff : ℕ, ∃ index > cutoff, a index = some value ∨ a index = some (-value)) →
    let score := fun index : ℕ => (if a index = some value then (1 : ℝ) else 0) -
      (if a index = some (-value) then (1 : ℝ) else 0)
    let count := fun (sign : ℤ) (limit : ℕ) =>
      (((Icc 1 limit).filter fun index => a index = some sign).card : ℝ)
    let mass := fun limit : ℕ => count value limit + count (-value) limit
    let branching := fun index : ℕ => collatzSteps index ≠ collatzSteps (index + 1) ∧
      a (2 * index) ≠ some 0 ∧ a (2 * index + 1) ≠ some 0
    ∀ tolerance : ℝ, 0 < tolerance → ∀ᶠ limit : ℕ in atTop, ∀ offset : Fin 2,
      |(∑ index ∈ (Icc 1 limit).filter branching,
          (score (2 * index) + score (2 * index + 1) - score index)) +
        (if offset.val = 0 then 0 else score (2 * limit + 2))| ≤
        tolerance * (mass (2 * limit + 1 + offset.val) - mass limit)

theorem main : H1 → H2 → OMA.R_OeisA153330_conjecture4_R3.H2 := by
  intro hnn hneg value habs
  rcases le_or_gt 0 value with h | h
  · exact hnn value h habs
  · exact hneg value h habs

end OMA.R_OeisA153330_conjecture4_R3_H2_R1
