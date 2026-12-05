import Mathlib

/-!
# The chance of room for a second interval in one-dimensional packing

Source: https://mathoverflow.net/questions/186534
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

This treats the one-dimensional packing with room length L strictly
between two and three. A first unit interval starting at x leaves
positive room for a second precisely when x < L-2 or x > 1. The
Lebesgue measure of those first starts is twice L-2, out of the
total start length L-1.
-/

namespace OMA.S_mo_186534

open Set MeasureTheory

def eligible (L : ℝ) : Set ℝ :=
  {x ∈ Icc 0 (L-1) | ∃ y ∈ Icc 0 (L-1), y+1<x ∨ x+1<y}

theorem main : ∀ (L : ℝ) (h₂ : 2 < L) (h₃ : L < 3),
    eligible L = Ico 0 (L-2) ∪ Ioc 1 (L-1) ∧
    (volume (eligible L)).toReal / (L-1) = 2*(L-2)/(L-1) := by
  sorry

end OMA.S_mo_186534
