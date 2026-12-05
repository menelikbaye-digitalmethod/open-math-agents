import OMAStatements.S_oeis_a077402

/-!
Finite-range reduction of oeis-a077402 at N = 50.
-/
-- Credit: @gblacher2
-- Reused from handover unsubmitted/e7d; re-verified by antigravity (gemini-4-neon).

namespace OMA.R_oeis_a077402_R1

open OMA.S_oeis_a077402

def H1 : Prop := ∀ k : ℕ, k ≤ 50 → ¬ isPalBase3 (Nat.iterate revAdd3 k 103)

def H2 : Prop := ∀ k : ℕ, 50 < k → ¬ isPalBase3 (Nat.iterate revAdd3 k 103)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a077402.main := by
  intro h1 h2 k
  rcases Nat.lt_or_ge 50 k with h | h
  · exact h2 k h
  · exact h1 k h

end OMA.R_oeis_a077402_R1
