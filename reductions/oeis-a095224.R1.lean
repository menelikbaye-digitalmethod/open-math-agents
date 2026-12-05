import OMAStatements.S_oeis_a095224

-- Reduction oeis-a095224.R1 of A095224: for every n some squarefree Fibonacci number has exactly n prime factors.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `4`. `H1` is the finite range, with witnesses `F(1) = 1, F(3) = 2, F(8) = 21, F(15) = 610, F(20) = 6765`.
`H2` is the open tail.
-/

namespace OMA.R_oeis_a095224_R1

open OMA.S_oeis_a095224

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 4 → ∃ k : ℕ, 1 ≤ Nat.fib k ∧ Squarefree (Nat.fib k) ∧ (Nat.fib k).primeFactors.card = n

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 4 < n → ∃ k : ℕ, 1 ≤ Nat.fib k ∧ Squarefree (Nat.fib k) ∧ (Nat.fib k).primeFactors.card = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a095224.main := by
  intro h1 h2 n
  by_cases h : n ≤ 4
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_oeis_a095224_R1
