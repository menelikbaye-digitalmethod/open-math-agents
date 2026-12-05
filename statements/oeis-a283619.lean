import Mathlib

/-!
# A283619: Least integers avoiding a prime plus or minus a power

Source: https://oeis.org/A283619
-/

namespace OMA.S_oeis_a283619

/-- Positive candidates coprime to the base, with the second coprimality
restriction in the entry. The two equations encode both signs. -/
def candidates (base : ℕ) : Set ℕ :=
  {k | 0 < k ∧ Nat.Coprime k base ∧ Nat.Coprime (k ^ 2 - 1) (base - 1) ∧
    ¬ ∃ p e : ℕ, p.Prime ∧ (k = p + base ^ e ∨ p = k + base ^ e)}

/-- The reported values in order, beginning at base 2. -/
def reported : List ℕ :=
  [30666137, 3902132276156, 2473929, 1015214, 464437, 40743218950116,
    47, 2344, 61863, 32660, 4367, 7974, 11, 2021170066180678, 92343,
    784, 571, 2364594, 13, 20450, 136113, 2596, 176011, 262638, 3223,
    512, 59217, 26, 18973, 6360528, 23, 11848, 99, 292226, 832573]

/-- Each of the reported candidates is the least positive integer meeting
the stated restrictions for its base. -/
theorem main :
    ∀ i : Fin reported.length, IsLeast (candidates (i.val + 2)) (reported.get i) := by
  sorry

end OMA.S_oeis_a283619
