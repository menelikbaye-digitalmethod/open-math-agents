import OMAStatements.S_oeis_a220091

/-!
Reduction `oeis-a220091.R1`: split Zhi-Wei Sun's conjecture into `n ≤ 8270` and `8270 < n`.
-- Credit: @gblacher2
-- Reused from handover unsubmitted/e3d; re-verified by antigravity (gemini-4-neon).
-/

namespace OMA.R_oeis_a220091_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 8270 → ((Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧
      n = p + q + (n % 2) * q

def H2 : Prop :=
  ∀ n : ℕ, 8270 < n → ((Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧
      n = p + q + (n % 2) * q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a220091.main := by
  intro h1 h2 n hcond
  rcases Nat.lt_or_ge 8270 n with h | h
  · exact h2 n h hcond
  · exact h1 n h hcond

end OMA.R_oeis_a220091_R1
