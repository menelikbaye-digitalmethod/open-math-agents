import OMAStatements.S_oeis_a077391
import Mathlib

namespace OMA.R_oeis_a077391_R1

open OMA.S_oeis_a077391

/-- The first two terms are nonzero (finite check). -/
def H1 : Prop := a 1 ≠ 0 ∧ a 2 ≠ 0

/-- For every length n ≥ 3 some n-digit number is a good prime. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → ∃ k, k < 9 * 10 ^ (n - 1) ∧ goodF n n (10 ^ (n - 1) + k) = true

/-- If some n-digit number is good, the search returns a nonzero value. -/
def H3 : Prop := ∀ n : ℕ, (∃ k, k < 9 * 10 ^ (n - 1) ∧ goodF n n (10 ^ (n - 1) + k) = true) → a n ≠ 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a077391.main := by
  intro h1 h2 h3 n hn
  by_cases h : n ≤ 2
  · interval_cases n
    · exact h1.1
    · exact h1.2
  · exact h3 n (h2 n (by omega))

end OMA.R_oeis_a077391_R1
