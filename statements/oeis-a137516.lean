import Mathlib

/-!
# A137516: Minimum products of Goldbach pairs, minus their sum

Source: https://oeis.org/A137516
Credit: @newguy13

The entry describes a multiplicative formulation of the Goldbach conjecture.
In this formulation, the sequence has a term at every index starting at 2.
-/

namespace OMA.S_oeis_a137516

/-- The products of prime pairs whose sum is `2 * n`. -/
def goldbachProducts (n : ℕ) : Finset ℕ :=
  ((Finset.range (2 * n + 1)).filter
    (fun p => p.Prime ∧ (2 * n - p).Prime)).image (fun p => p * (2 * n - p))

/-- The least Goldbach product at index `n`, diminished by `2 * n`. -/
def IsTerm (n a : ℕ) : Prop :=
  ∃ m, IsLeast (↑(goldbachProducts n) : Set ℕ) m ∧ a = m - 2 * n

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ a : ℕ, IsTerm n a := by
  sorry

end OMA.S_oeis_a137516
