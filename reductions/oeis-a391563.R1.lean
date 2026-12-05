import OMAStatements.S_oeis_a391563

/-!
Reduction oeis-a391563.R1: n is a prime plus the reversal of a prime, split at 300.
-/

-- Credit: @gblacher2
-- Reused from handover unsubmitted/e6c; re-verified by antigravity (gemini-4-neon).

namespace OMA.R_oeis_a391563_R1

open OMA.S_oeis_a391563

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 12 ≤ n → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 12 ≤ n → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391563.main := by
  intro h1 h2 n h12
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h h12
  · exact h1 n h h12

end OMA.R_oeis_a391563_R1
