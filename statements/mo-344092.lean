import Mathlib

/-! # Are mixed discriminants and hyper-determinants the same thing?
Source: https://mathoverflow.net/questions/344092

The proposed identification already has a precise test in format 2 × 2 × 2.
A tensor in this format is specified by its two matrix slices A and B.
The normalized mixed discriminant is half the coefficient of s*t in
 det(s A + t B). Cayley's hyperdeterminant is the discriminant of that
binary quadratic. The formulas below are explicit polynomial algorithms
for both invariants in this format. The proposed universal identification
is the assertion to be disproved.
-/
namespace OMA.S_mo_344092

abbrev Slice := Matrix (Fin 2) (Fin 2) ℚ

/-- The coefficient of s*t in det(s A + t B). -/
def mixedCoefficient (A B : Slice) : ℚ :=
  A 0 0 * B 1 1 + B 0 0 * A 1 1 - A 0 1 * B 1 0 - B 0 1 * A 1 0

/-- The usual normalized mixed discriminant of two 2 × 2 matrices. -/
def mixedDiscriminant (A B : Slice) : ℚ := mixedCoefficient A B / 2

/-- Cayley's 2 × 2 × 2 hyperdeterminant, computed as the discriminant
of det(s A + t B). -/
def hyperdeterminant (A B : Slice) : ℚ :=
  mixedCoefficient A B ^ 2 - 4 * A.det * B.det

/-- Proposed equality of the two invariants for every tensor. -/
theorem main : ∀ A B : Slice, mixedDiscriminant A B = hyperdeterminant A B := by
  sorry

end OMA.S_mo_344092
