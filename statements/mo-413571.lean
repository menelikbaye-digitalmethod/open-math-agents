import Mathlib

/-! Source: https://mathoverflow.net/questions/413571 -/

namespace OMA.S_mo_413571

/-- Counts ordered pairs of bounded natural numbers with sum (r+1)p-1.
The bounds on the first and second summand are n and n+2p-j-1. -/
def ways (n p j r : ℕ) : ℕ :=
  ((Finset.range (n+1)).filter (fun x =>
    x ≤ r*p+p-1 ∧ r*p+p-1 ≤ x + (n+p+(p-j)-1))).card

theorem main : ∀ (n p j : ℕ), 0 < p → j ≤ p → ∀ r : ℕ,
    (∀ s, ways n p j s ≤ ways n p j r) ↔
      ∃ i ≤ p-j, (n+i)/p = r := by sorry

end OMA.S_mo_413571
