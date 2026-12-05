import OMAStatements.S_oeis_a099468

/-! Reduction of A099468 (every odd Good n lies in the 18 listed terms) to the finite range n at most 400 and the open tail n greater than 400. -/
-- Credit: @gblacher2
-- Reused from handover unsubmitted/e4; re-verified by antigravity (gemini-4-neon).

open OMA.S_oeis_a099468

namespace OMA.R_oeis_a099468_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 400 → Odd n → Good n → n ∈ terms

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 400 < n → Odd n → Good n → n ∈ terms

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a099468.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a099468_R1
