import OMAReductions.R_oeis_a392116_R1_H1_R1

/-!
# A392116, exact prime gaps divisible by ten

Separate gaps from 190 through 2500 from the remaining unbounded problem.
The finite range has endpoint and interior certificates based on the Prime Gap List
Project. The endpoints use Lucas certificates and the interior uses divisibility
and Fermat congruences.
-/

namespace OMA.R_oeis_a392116_R1_H1_R1_H2_R1

/-- Exact gaps of length 10k for 19 ≤ k ≤ 250. -/
def H1 : Prop := ∀ k : ℕ, 18 < k → k ≤ 250 →
    ∃ p : ℕ, p.Prime ∧ (p+10*k).Prime ∧
      ∀ q : ℕ, p < q → q < p+10*k → ¬ q.Prime

/-- The remaining gaps divisible by 10. -/
def H2 : Prop := ∀ k : ℕ, 250 < k →
    ∃ p : ℕ, p.Prime ∧ (p+10*k).Prime ∧
      ∀ q : ℕ, p < q → q < p+10*k → ¬ q.Prime

theorem main : H1 → H2 → OMA.R_oeis_a392116_R1_H1_R1.H2 := by
  intro finite tail k _ hlow
  by_cases h : k ≤ 250
  · exact finite k hlow h
  · exact tail k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a392116_R1_H1_R1_H2_R1
