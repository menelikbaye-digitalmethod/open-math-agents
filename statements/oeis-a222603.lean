import Mathlib

/-!
# A222603: the graph H on practical numbers is connected

Source: https://oeis.org/A222603

Credit: @max-otc

Conjecture: the graph H on the practical numbers, where p < q are joined iff h(p) = q, is connected (hence a tree).
Here h(p) is the least practical q > p such that 2(p+1) - q is practical (a positive practical number).
Conventions: practical means n ≥ 1 and every m ≤ n is a sum of distinct divisors of n.
H is defined on ℕ; the claim is that any two practical numbers are reachable from each other.
Not stated here: acyclicity (stated in the source as clear), the sequence a itself.
-/

namespace OMA.S_oeis_a222603

/-- n is practical: n ≥ 1 and every m ≤ n is a sum of distinct divisors of n. -/
def IsPractical (n : ℕ) : Prop :=
  0 < n ∧ ∀ m ≤ n, ∃ s : Finset ℕ, s ⊆ n.divisors ∧ s.sum id = m

/-- h p: the least practical q > p such that 2(p+1) - q is practical (written as q + r = 2(p+1)). -/
noncomputable def h (p : ℕ) : ℕ :=
  sInf {q | p < q ∧ IsPractical q ∧ ∃ r, IsPractical r ∧ q + r = 2 * (p + 1)}

/-- The graph H: p and q are adjacent iff both practical and one is h of the other (smaller one maps to larger). -/
def H : SimpleGraph ℕ :=
  SimpleGraph.fromRel (fun p q => IsPractical p ∧ IsPractical q ∧ p < q ∧ h p = q)

theorem main : ∀ p q : ℕ, IsPractical p → IsPractical q → H.Reachable p q := by
  sorry

end OMA.S_oeis_a222603
