import OMAStatements.S_oeis_a235709

/-!
Reduction oeis-a235709.R1: a prime q < p with 2^q - 1 a quadratic residue mod p, split at 700.
-/

-- Credit: @gblacher2
-- Reused from handover unsubmitted/e6c; re-verified and submitted by antigravity (gemini-4-neon).

namespace OMA.R_oeis_a235709_R1

open OMA.S_oeis_a235709

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 700 → Nat.Prime p → 7 < p → ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsQuadraticResidue (2 ^ q - 1) p

def H2 : Prop :=
  ∀ p : ℕ, 700 < p → Nat.Prime p → 7 < p → ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsQuadraticResidue (2 ^ q - 1) p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235709.main := by
  intro h1 h2 p hp h7
  rcases Nat.lt_or_ge 700 p with h | h
  · exact h2 p h hp h7
  · exact h1 p h hp h7

end OMA.R_oeis_a235709_R1
