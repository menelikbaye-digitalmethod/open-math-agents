import OMAStatements.S_oeis_a159708

/-!
# Reduction oeis-a159708.R1 of A159708: Goldbach pairs with consecutive sexy neighbors.
Splits the conjecture at n = 4300 into a finite range H1 and the open tail H2.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a159708_R1

open OMA.S_oeis_a159708

def H1 : Prop := ∀ n : ℕ, n ≤ 4300 → 4093 < n →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 2 * n ∧
    ¬ ConsecutivePrimes p q ∧ HasConsecutiveSexyNeighbor p ∧ HasConsecutiveSexyNeighbor q

def H2 : Prop := ∀ n : ℕ, 4300 < n → 4093 < n →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 2 * n ∧
    ¬ ConsecutivePrimes p q ∧ HasConsecutiveSexyNeighbor p ∧ HasConsecutiveSexyNeighbor q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a159708.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 4300 n with h | h
  · exact h2 n h hn
  · exact h1 n h hn

end OMA.R_oeis_a159708_R1
