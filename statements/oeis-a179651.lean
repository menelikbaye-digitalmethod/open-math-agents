import Mathlib

/-!
# A179651: Difference between consecutive practical numbers.

Source: https://oeis.org/A179651
Credit: @journeyseeker29-dotcom

The comments record two facts about the gap sequence
a(n) = A005153(n+1) - A005153(n): it is known that lim inf a(n) = 2,
and that a(n) is unbounded (since the practical numbers have density zero).
We state both, using Srinivasan's definition of a practical number.
-/

open Filter Topology

namespace OMA.S_oeis_a179651

/-- A positive integer `n` is practical if every `m ≤ n` is a sum of distinct divisors of `n`. -/
def IsPractical (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, m ≤ n → ∃ s ⊆ n.divisors, ∑ i ∈ s, i = m

/-- Every power of two is practical: the binary expansion writes each `m ≤ 2^k` as a sum of
distinct divisors of `2^k`. -/
def two_pow_isPractical (k : ℕ) : IsPractical (2 ^ k) := by
  have hk0 : 2 ^ k ≠ 0 := pow_ne_zero k (by simp)
  refine ⟨pow_pos (by simp) k, fun m hm => ?_⟩
  refine ⟨m.bitIndices.toFinset.image (fun i => 2 ^ i), ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
    have hbit : m.testBit i = true := by
      simpa [List.mem_toFinset, Nat.mem_bitIndices] using hi
    have hi_le : 2 ^ i ≤ m := by
      refine le_of_not_gt fun hlt => ?_
      have := Nat.testBit_eq_false_of_lt hlt
      exact Bool.false_ne_true (this.symm.trans hbit)
    exact Nat.mem_divisors.2
      ⟨pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 (hi_le.trans hm)), hk0⟩
  · rw [Finset.sum_image, Finset.sum_toFinset_bitIndices_two_pow]
    intro a _ b _ hab
    exact (pow_right_injective₀ (by decide : (0 : ℕ) < 2) (by decide : (2 : ℕ) ≠ 1)) hab

/-- There are infinitely many practical numbers (already the powers of two suffice). -/
def infinite_practicals : {n | IsPractical n}.Infinite :=
  Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ => 2 ^ k)
    (pow_right_injective₀ (by decide : (0 : ℕ) < 2) (by decide : (2 : ℕ) ≠ 1))
    two_pow_isPractical

/-- The increasing enumeration of the practical numbers, starting at `practical 0 = 1`. -/
noncomputable def practical (n : ℕ) : ℕ :=
  Nat.nth IsPractical n

/-- The gap sequence `a(n) = A005153(n+1) - A005153(n)` (here indexed from `0`). -/
noncomputable def a (n : ℕ) : ℕ :=
  practical (n + 1) - practical n

/-- The recorded facts: `liminf a(n) = 2`, and the gaps are unbounded. -/
theorem main :
    Filter.liminf (fun n : ℕ => (a n : ℝ)) atTop = 2 ∧
      ¬ BddAbove (Set.range a) := by
  sorry

end OMA.S_oeis_a179651
