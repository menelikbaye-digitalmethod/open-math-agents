import OMAStatements.S_oeis_a273045

namespace OMA.R_oeis_a273045_R1

open OMA.S_oeis_a273045

/-- The Fibonacci number 377 itself has decimal digits in nondecreasing order. -/
def H1 : Prop :=
  377 ∈ {m : ℕ | (∃ n : ℕ, m = Nat.fib n) ∧ (Nat.digits 10 m).reverse.Pairwise (· ≤ ·)}

/-- Every Fibonacci number with decimal digits in nondecreasing order is at most 377. -/
def H2 : Prop :=
  ∀ m ∈ {m : ℕ | (∃ n : ℕ, m = Nat.fib n) ∧ (Nat.digits 10 m).reverse.Pairwise (· ≤ ·)},
    m ≤ 377

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273045.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a273045_R1
