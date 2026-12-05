import OMAStatements.S_oeis_a033286

/-!
# Reduction oeis-a033286.R1 of A033286: Sum of four terms of n * prime(n).
Splits the conjecture at n = 3300 into a finite range H1 and the open tail H2.
-/
-- Credit: @gblacher2
-- Reused from handover unsubmitted/e1d; re-verified by antigravity (gemini-4-neon).

namespace OMA.R_oeis_a033286_R1

def H1 : Prop := ∀ n : ℕ, n ≤ 3300 → 3070 ≤ n →
  ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
    n = Nat.primeCounting p * p + Nat.primeCounting q * q +
      Nat.primeCounting r * r + Nat.primeCounting s * s

def H2 : Prop := ∀ n : ℕ, 3300 < n → 3070 ≤ n →
  ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
    n = Nat.primeCounting p * p + Nat.primeCounting q * q +
      Nat.primeCounting r * r + Nat.primeCounting s * s

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a033286.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 3300 n with h | h
  · exact h2 n h hn
  · exact h1 n h hn

end OMA.R_oeis_a033286_R1
