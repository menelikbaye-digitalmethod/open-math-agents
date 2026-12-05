import Mathlib

/-!
# Partial sums of partitions

Source: https://mathoverflow.net/questions/136499
Credit: @SenhorVazquez

The partitions are the cycle types of two independent uniform permutations.
A proper nonempty sum of cycle lengths is the cardinality of a nonempty
proper invariant subset. Equal parts of a partition retain their multiplicities.
-/

namespace OMA.S_mo_136499

open scoped BigOperators

/-- The permutations have nonempty proper invariant subsets of the same size. -/
def ShareFixedSize {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : Prop :=
  ∃ a b : Finset (Fin n),
    a.image σ = a ∧ b.image τ = b ∧ 0 < a.card ∧ a.card < n ∧ a.card = b.card

/-- The two partitions share a nonempty proper sum of parts. -/
def ShareSubsum {n : ℕ} (p q : Nat.Partition n) : Prop :=
  ∃ a b : Multiset ℕ,
    a ≤ p.parts ∧ b ≤ q.parts ∧ 0 < a.sum ∧ a.sum < n ∧ a.sum = b.sum

/-- The probability of a particular cycle type, including cycles of length one. -/
def cycleTypeWeight {n : ℕ} (p : Nat.Partition n) : ℚ :=
  let z : ℕ := ∏ k ∈ p.parts.toFinset, k ^ p.parts.count k * (p.parts.count k).factorial
  1 / (z : ℚ)

/-- Sum the probabilities of exactly those pairs of cycle types with no common sum. -/
noncomputable def partitionProbability (n : ℕ) : ℚ := by
  classical
  exact ∑ p : Nat.Partition n, ∑ q : Nat.Partition n,
    if ShareSubsum p q then 0 else cycleTypeWeight p * cycleTypeWeight q

/-- The exact probability asked for, as a weighted sum over integer partitions. -/
theorem main : ∀ n : ℕ, 0 < n →
    (Nat.card { pair : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
      ¬ ShareFixedSize pair.1 pair.2 } : ℚ) / (n.factorial : ℚ) ^ 2 =
      partitionProbability n := by
  sorry

end OMA.S_mo_136499
