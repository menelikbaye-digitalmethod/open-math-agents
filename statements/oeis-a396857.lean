import Mathlib

/-!
# Initial differences between integer tetrations

Source: https://oeis.org/A396857.
The nine displayed tower values generate the 37 listed differences,
including zero. The conjectural part is the absence of any additional
difference through the last listed value, with unrestricted tower sizes.
-/

namespace OMA.S_oeis_a396857

def tower (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | h + 1 => a ^ tower a h

def smallTowers : Finset ℕ :=
  {4, 16, 27, 256, 3125, 46656, 65536, 823543, 16777216}

def IsDifference (d : ℕ) : Prop :=
  ∃ a b h k : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ h ∧ 2 ≤ k ∧
    Nat.dist (tower a h) (tower b k) = d

theorem main :
    ∀ d : ℕ, d ≤ 16777212 →
      (IsDifference d ↔ ∃ x ∈ smallTowers, ∃ y ∈ smallTowers, Nat.dist x y = d) := by
  sorry

end OMA.S_oeis_a396857
