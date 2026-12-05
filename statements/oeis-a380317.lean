import Mathlib

namespace OMA.S_oeis_a380317

/-- The starting index of run `i` if the preceding run lengths are given by `a`.
The Lean indices start at zero. -/
def runStart (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, a j

/-- The signed first difference at index `i`. -/
def firstDifference (a : ℕ → ℕ) (i : ℕ) : ℤ :=
  (a (i + 1) : ℤ) - (a i : ℤ)

/-- A positive sequence that lists the lengths of its own first-difference
runs. Each run is constant, and its first successor has a different value. -/
def HasOwnRunLengths (a : ℕ → ℕ) : Prop :=
  (∀ i, 0 < a i) ∧ ∀ i,
    (∀ j < a i, firstDifference a (runStart a i + j) = firstDifference a (runStart a i)) ∧
    firstDifference a (runStart a (i + 1)) ≠ firstDifference a (runStart a i)

/-- A380317 is the lexicographically first sequence with this property. -/
def IsA380317 (a : ℕ → ℕ) : Prop :=
  HasOwnRunLengths a ∧ ∀ b, HasOwnRunLengths b →
    a = b ∨ ∃ i, (∀ j < i, a j = b j) ∧ a i < b i

/-- Every positive integer occurs in OEIS A380317. -/
theorem main : ∃ a, IsA380317 a ∧ ∀ k : ℕ, 0 < k → ∃ i, a i = k := by
  sorry

end OMA.S_oeis_a380317
