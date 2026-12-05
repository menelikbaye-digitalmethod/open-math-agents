import OMAStatements.S_oeis_a214498

/-! Reduction of A214498 (for n above 0 some k makes (3^n + k) 2^n - 1 and (3^n + k) 2^n + 1 twin primes) to the finite range n at most 10 and the open tail n greater than 10. -/
-- Credit: @gblacher2

namespace OMA.R_oeis_a214498_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 10 → 0 < n → ∃ k : ℕ, ((3 ^ n + k) * 2 ^ n - 1).Prime ∧ ((3 ^ n + k) * 2 ^ n + 1).Prime

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 10 < n → 0 < n → ∃ k : ℕ, ((3 ^ n + k) * 2 ^ n - 1).Prime ∧ ((3 ^ n + k) * 2 ^ n + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214498.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 10 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a214498_R1
