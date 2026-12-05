import OMAStatements.S_oeis_a188542

/-!
Reduction oeis-a188542.R1: splits the prime-in-cubic-interval conjecture at n = 200.
-/

-- Credit: @gblacher2

namespace OMA.R_oeis_a188542_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 200 → 1 ≤ n → ∃ p : ℕ, p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → 1 ≤ n → ∃ p : ℕ, p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a188542.main := by
  intro h1 h2 n h1n
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h h1n
  · exact h1 n h h1n

end OMA.R_oeis_a188542_R1
