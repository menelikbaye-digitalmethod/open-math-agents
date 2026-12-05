import Mathlib

/-!
# No-three-in-line: 2n points on the n × n grid for 2 ≤ n ≤ 60

Source: https://arxiv.org/abs/2602.07751
Credit: @max-otc

Claim: for every n with 2 ≤ n ≤ 60 there is a set of 2n points of the n × n grid
{0,...,n-1}² with no three collinear.
Convention: n = 1 is excluded, since the 1 × 1 grid has only one point and 2n = 2 is impossible
(the paper's claim concerns D(n) = 2n for n ≥ 2). Collinearity is tested by the integer cross product.
Not stated here: the consequence about the smallest n for which D(n) = 2n is unknown.
-/

namespace OMA.S_arxiv_2602_07751

/-- Three points of the integer grid are collinear iff the cross product vanishes. -/
def Collinear3 (p q r : ℕ × ℕ) : Prop :=
  ((q.1 : ℤ) - p.1) * ((r.2 : ℤ) - p.2) - ((q.2 : ℤ) - p.2) * ((r.1 : ℤ) - p.1) = 0

/-- A finite set of points has no three distinct collinear points. -/
def NoThreeCollinear (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → ¬ Collinear3 p q r

theorem main : ∀ n : ℕ, 2 ≤ n → n ≤ 60 →
    ∃ S : Finset (ℕ × ℕ), S ⊆ Finset.range n ×ˢ Finset.range n ∧ S.card = 2 * n ∧
      NoThreeCollinear S := by
  sorry

end OMA.S_arxiv_2602_07751
