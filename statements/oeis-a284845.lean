import Mathlib

/-!
# A284845: Circular 4-successions

Source: https://oeis.org/A284845
Source: https://oeis.org/A277609
Credit: Enrique Navarrete (sequence), R. J. Mathar (conjecture)
Text credit: OEIS Foundation, CC BY-SA 4.0.

For n ≥ 1, the sequence counts permutations of 1 through n + 4 with no
adjacent increase of 4, including the pair formed by the last and first
entries. Use zero-based labels in Lean. At the index used in the conjecture,
A277609 counts the cyclic permutations of the same labels with those
increases forbidden. Each cycle has a unique representative with zero first.
-/

namespace OMA.S_oeis_a284845

/-- A forbidden increase is tested on labels as integers, including at the wrap. -/
def avoids (n : ℕ) (p : Equiv.Perm (Fin (n + 4))) : Bool :=
  decide (∀ i : Fin (n + 4), (p (i + 1)).val ≠ (p i).val + 4)

abbrev Allowed (n : ℕ) := {p : Equiv.Perm (Fin (n + 4)) // avoids n p = true}

/-- A cyclic permutation is represented by its rotation that starts at zero. -/
abbrev Cycle (n : ℕ) :=
  {p : Equiv.Perm (Fin (n + 4)) // avoids n p = true ∧ p 0 = 0}

theorem main : ∀ n : ℕ, 1 ≤ n →
    Fintype.card (Allowed n) = (n + 4) * Fintype.card (Cycle n) := by sorry

end OMA.S_oeis_a284845
