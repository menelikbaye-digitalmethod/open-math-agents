import Mathlib

/-!
# OEIS A227569: no complementary pair with F = 2

Source: https://oeis.org/A227569

Credit: @max-otc

Conjecture: there are no pairs of complementary strictly increasing sequences a, b of the positive integers (disjoint ranges, union = all positive integers) with F[a] + F[b] = 2, where F[a] = 1/a(1) + 1/(a(1)a(2)) + 1/(a(1)a(2)a(3)) + ...
Conventions: sequences are indexed from 0 in Lean (a 0 is a(1)); both sequences are infinite and strictly increasing; sums are real tsums.
-/

namespace OMA.S_oeis_a227569

/-- F of a sequence: the sum over n of 1 / (a 0 * a 1 * ... * a n). -/
noncomputable def F (a : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, 1 / ∏ i ∈ Finset.range (n + 1), (a i : ℝ)

theorem main : ¬ ∃ a b : ℕ → ℕ, StrictMono a ∧ StrictMono b ∧
    Disjoint (Set.range a) (Set.range b) ∧
    Set.range a ∪ Set.range b = {m : ℕ | 0 < m} ∧
    F a + F b = 2 := by
  sorry

end OMA.S_oeis_a227569
