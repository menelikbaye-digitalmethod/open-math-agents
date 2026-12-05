import Mathlib

/-!
# Partitions restricted to certain summands

Source: https://mathoverflow.net/questions/339124

Credit: @max-otc

Claim: for every positive integer n there is a subset s of {1,...,n} such that the number of
partitions of n with all parts in s equals p(n)/2 when p(n) is even, and equals (p(n)+1)/2 or
(p(n)-1)/2 when p(n) is odd.
Conventions: the question's 'if n is odd' is read as 'if p(n) is odd', as the example and the formula suggest.
n ranges over n ≥ 1, and p(n) is the cardinality of Nat.Partition n.
-/

namespace OMA.S_mo_339124

/-- Number of partitions of n all of whose parts lie in s. -/
def restrictedCount (n : ℕ) (s : Finset ℕ) : ℕ :=
  (Finset.univ.filter (fun q : Nat.Partition n => ∀ i ∈ q.parts, i ∈ s)).card

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 n ∧
    (Even (Fintype.card (Nat.Partition n)) →
      2 * restrictedCount n s = Fintype.card (Nat.Partition n)) ∧
    (Odd (Fintype.card (Nat.Partition n)) →
      (2 * restrictedCount n s + 1 = Fintype.card (Nat.Partition n) ∨
       2 * restrictedCount n s = Fintype.card (Nat.Partition n) + 1)) := by
  sorry

end OMA.S_mo_339124
