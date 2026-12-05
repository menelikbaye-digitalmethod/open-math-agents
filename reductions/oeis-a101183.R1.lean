import OMAStatements.S_oeis_a101183
import Mathlib

namespace OMA.R_oeis_a101183_R1

open OMA.S_oeis_a101183

/-- Single-digit case: for 1 ≤ n ≤ 9 some positive iterate of f is a multiple of n. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n < 10 → ∃ k : ℕ, 0 < k ∧ n ∣ f^[k] n

/-- Multi-digit case: for n ≥ 10 some positive iterate of f is a multiple of n. -/
def H2 : Prop := ∀ n : ℕ, 10 ≤ n → ∃ k : ℕ, 0 < k ∧ n ∣ f^[k] n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a101183.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 10 with h | h
  · exact h1 n hn h
  · exact h2 n h

end OMA.R_oeis_a101183_R1
