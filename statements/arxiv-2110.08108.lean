import Mathlib

namespace OMA.S_arxiv_2110_08108

open Finset

/-- One copy of each of the positive parts at most m. Its sum is m(m+1)/2. -/
def requiredParts (m : ℕ) : Multiset ℕ := (Icc 1 m).val

noncomputable def covers (n m : ℕ) : Finset (Nat.Partition n) := by
  classical
  exact univ.filter (fun p => requiredParts m ≤ p.parts)

/-- The number of partitions of n whose least missing positive part is m+1. -/
noncomputable def mexCount (n m : ℕ) : ℕ :=
  (covers n m \ covers n (m + 1)).card

/-- The partition number at n minus the mth triangular number, with the
partition number at a negative argument defined to be zero. -/
noncomputable def shiftedPartitionCount (n m : ℕ) : ℕ :=
  if (requiredParts m).sum ≤ n then Fintype.card (Nat.Partition (n - (requiredParts m).sum))
  else 0

/--
Nayandeep Deka Baruah, Subhash Chand Bhoria, Pramod Eyyunni, and Bibekananda Maji,
*A refinement of a result of Andrews and Newman on the sum of minimal excludants*,
arXiv:2110.08108v2, Theorem 2.4 (https://arxiv.org/abs/2110.08108).

The generating polynomial for the positive kth power of the minimal excludant
is a weighted first difference of the partition numbers shifted by triangular
numbers. Terms outside the displayed finite ranges vanish.
-/
theorem main : ∀ (n k : ℕ), 0 < k → ∀ z : ℂ,
    (∑ m ∈ range (n + 1), (mexCount n m : ℂ) * ((m + 1 : ℕ) : ℂ) ^ k * z ^ (m + 1)) =
      ∑ m ∈ range (n + 1),
        ((((m + 1 : ℕ) : ℂ) ^ k * z ^ (m + 1)) - ((m : ℂ) ^ k * z ^ m)) *
          (shiftedPartitionCount n m : ℂ) := by sorry

end OMA.S_arxiv_2110_08108
