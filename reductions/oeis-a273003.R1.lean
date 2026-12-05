import OMAStatements.S_oeis_a273003

namespace OMA.R_oeis_a273003_R1

open OMA.S_oeis_a273003

/-- The Fibonacci number 987 itself has decimal digits in descending order. -/
def H1 : Prop :=
  987 ∈ {x : ℕ | ∃ n : ℕ, Nat.fib n = x ∧ IsDescendingDigits x}

/-- Every Fibonacci number with decimal digits in descending order is at most 987. -/
def H2 : Prop :=
  ∀ x ∈ {x : ℕ | ∃ n : ℕ, Nat.fib n = x ∧ IsDescendingDigits x}, x ≤ 987

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273003.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a273003_R1
