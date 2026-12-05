import Mathlib

namespace OMA.S_oeis_a332067

def segment (start : ℤ × ℤ) (vertical : Bool) (length : ℕ) : Set (ℤ × ℤ) :=
  {cell | ∃ i : ℕ, i < length ∧
    cell = if vertical then (start.1, start.2 + i) else (start.1 + i, start.2)}

structure Move where
  value : ℕ
  start : ℤ × ℤ
  vertical : Bool

def Move.cells (move : Move) : Set (ℤ × ℤ) :=
  segment move.start move.vertical (Nat.digits 10 move.value).length

/-- Once all shorter numbers have been used, an empty square with room for
at most d consecutive empty squares in either direction stays empty. -/
theorem main : ∀ (moves : ℕ → Move) (filled : ℕ → Set (ℤ × ℤ))
    (cell : ℤ × ℤ) (t d : ℕ),
    (∀ s, 0 < (moves s).value) →
    Function.Injective (fun s => (moves s).value) →
    (∀ n : ℕ, 0 < n → n < 10 ^ d → ∃ s < t, (moves s).value = n) →
    (∀ s, Disjoint (filled s) (moves s).cells) →
    (∀ s, filled (s + 1) = filled s ∪ (moves s).cells) →
    cell ∉ filled t →
    (∀ start vertical length, cell ∈ segment start vertical length →
      Disjoint (filled t) (segment start vertical length) → length ≤ d) →
    ∀ s ≥ t, cell ∉ filled s := by
  sorry

end OMA.S_oeis_a332067
