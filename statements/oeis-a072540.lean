import Mathlib

/-!
# OEIS A072540: Conjecturally absent gaps between consecutive Ulam numbers

Source: https://oeis.org/A072540

The original six conjectured gaps and the five explicitly proposed
later gaps are included. The standard Ulam sequence starts with 1
and 2, and only pairs of distinct earlier terms contribute.
-/

namespace OMA.S_oeis_a072540

def conjecturedGaps : Finset ℕ :=
  {6, 11, 14, 16, 18, 21, 23, 26, 28, 31, 33}

def representations (a : ℕ → ℕ) (n x : ℕ) : ℕ :=
  (((Finset.range n).product (Finset.range n)).filter fun ij =>
    ij.1 < ij.2 ∧ a ij.1 + a ij.2 = x).card

def IsUlamSequence (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 2 ∧ ∀ n : ℕ, 2 ≤ n →
    IsLeast {x | a (n - 1) < x ∧ representations a n x = 1} (a n)

theorem main :
    ∃ a : ℕ → ℕ, IsUlamSequence a ∧ ∀ n : ℕ, a (n + 1) - a n ∉ conjecturedGaps := by
  sorry

end OMA.S_oeis_a072540
