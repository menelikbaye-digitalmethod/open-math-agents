import Mathlib

namespace OMA.S_oeis_a089705

/-- The digit in position k, numbered from the units digit (position 1)
as in the entry's examples and digit-generation program. -/
def digit (m k : ℕ) : ℕ := m / 10^(k-1) % 10

def admissible (n m : ℕ) : Prop :=
  10^(n-1) ≤ m ∧ m < 10^n ∧ m.Prime ∧ digit m 1 = 1 ∧
    ∀ k, 2 ≤ k → k ≤ n →
      if k.Prime then digit m k ∈ ({2, 3, 5, 7} : Finset ℕ)
      else digit m k ∈ ({0, 4, 6, 8, 9} : Finset ℕ)

/-- In the smallest qualifying prime, each interior composite place
is occupied by zero. The leading and units places are excluded. -/
theorem main :
    ∀ n m : ℕ, 2 ≤ n → IsLeast {x : ℕ | admissible n x} m →
      ∀ k : ℕ, 2 ≤ k → k < n → ¬ k.Prime → digit m k = 0 := by
  sorry

end OMA.S_oeis_a089705
