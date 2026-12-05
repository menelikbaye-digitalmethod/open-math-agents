import OMAStatements.S_oeis_a087952

/-!
Reduction oeis-a087952.R1: splits the prime-congruent-to-1-mod-n conjecture at n = 250.
-/

-- Credit: @gblacher2

namespace OMA.R_oeis_a087952_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 250 → 1 < n → ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 250 < n → 1 < n → ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087952.main := by
  intro h1 h2 n h1n
  rcases Nat.lt_or_ge 250 n with h | h
  · exact h2 n h h1n
  · exact h1 n h h1n

end OMA.R_oeis_a087952_R1
