import Mathlib

namespace OMA.S_oeis_a256661

/-- Membership in row L of Kimberling's array. After the initial ceiling 1,
the greedy step for x chooses F(j+3) precisely on F(j+2)<x≤F(j+3).
Its nonnegative residual r is characterized by x+r=F(j+3). -/
def inRow : ℕ → ℕ → Prop
  | 0, x => x = 0
  | L+1, x => (L=0 ∧ x=1) ∨ ∃ j r : ℕ,
      Nat.fib (j+2) < x ∧ x+r = Nat.fib (j+3) ∧ inRow L r

/-- The OEIS number A127546(t), with its original offset zero. -/
def threeSquares (t : ℕ) : ℕ :=
  Nat.fib t ^ 2 + Nat.fib (t+1) ^ 2 + Nat.fib (t+2) ^ 2

/-- The first two entries in every positive-length row, with their rank
established among all integers that have this greedy representation length. -/
theorem main : ∀ t : ℕ,
    inRow (t+1) (Nat.fib (t+2)^2) ∧
    inRow (t+1) (threeSquares t) ∧
    Nat.fib (t+2)^2 < threeSquares t ∧
    (∀ x : ℕ, inRow (t+1) x → x = Nat.fib (t+2)^2 ∨ threeSquares t ≤ x) := by
  sorry

end OMA.S_oeis_a256661
