import Mathlib

namespace OMA.S_mo_138313

open Finset

/-- S records the zero-based positions of the red balls in the draw order. -/
def redFirst (N n : ℕ) (S : Finset ℕ) : Prop :=
  ∃ m ≤ N, n ≤ (S ∩ range m).card ∧ (range m \ S).card < n

noncomputable def probability (R B n : ℕ) : ℚ := by
  classical
  exact ((((range (R+B)).powersetCard R).filter (redFirst (R+B) n)).card : ℚ) /
    ((range (R+B)).powersetCard R).card

theorem main : ∀ R B n : ℕ, 0 < n →
    let w := min (R+B) (2*n-1)
    probability R B n =
      ((∑ j ∈ Icc n (min w R), w.choose j * ((R+B-w).choose (R-j)) : ℕ) : ℚ) /
        (R+B).choose R := by sorry

end OMA.S_mo_138313
