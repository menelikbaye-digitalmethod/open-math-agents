import OMAStatements.S_oeis_a166945

/-!
# Reduction oeis-a166945.R1 of A166945: Record differences of A166944 are twin primes.
Splits the conjecture at n = 200 into a finite range H1 and the open tail H2.
-/
-- Credit: @gblacher2
-- Reused from handover unsubmitted/e1d; re-verified by antigravity (gemini-4-neon).

namespace OMA.R_oeis_a166945_R1

open OMA.S_oeis_a166945

def H1 : Prop := ∀ n : ℕ, n ≤ 200 → 2 ≤ n →
    (∀ k : ℕ, 2 ≤ k → k < n → diff k < diff n) → 5 < diff n →
    Nat.Prime (diff n) ∧ Nat.Prime (diff n - 2)

def H2 : Prop := ∀ n : ℕ, 200 < n → 2 ≤ n →
    (∀ k : ℕ, 2 ≤ k → k < n → diff k < diff n) → 5 < diff n →
    Nat.Prime (diff n) ∧ Nat.Prime (diff n - 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a166945.main := by
  intro h1 h2 n hn hrec hgt
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h hn hrec hgt
  · exact h1 n h hn hrec hgt

end OMA.R_oeis_a166945_R1
