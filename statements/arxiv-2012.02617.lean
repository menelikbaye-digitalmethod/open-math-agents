import Mathlib

/-!
# Truncating majorization constraints for bounded row sums

Shmuel Onn, *On Line Sum Optimization*, Section 2, Part 2, bounded-row-sum
majorization criterion.
https://arxiv.org/abs/2012.02617

The conjugate row-sum tuple is zero after the row-sum bound b. To test whether
a nonincreasing column-sum tuple of the same total is majorized by it, it
therefore suffices to check prefixes through b. This is the reduction used to
retain only the b largest column sums in each state of the algorithm.
-/

namespace OMA.S_arxiv_2012_02617

def conjugate {m n : ℕ} (r : Fin m → ℕ) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i => j.val < r i).card

def prefixSum {n : ℕ} (c : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), c j

theorem main : ∀ (m n b : ℕ) (r : Fin m → ℕ) (c : Fin n → ℕ),
    0 < m → 0 < n → (∀ i, r i ≤ n) → (∀ i, r i ≤ b) → Antitone c →
    (∑ j, c j) = ∑ j : Fin n, conjugate r j →
    ((∀ k ≤ n, prefixSum c k ≤ prefixSum (conjugate (n := n) r) k) ↔
     (∀ k ≤ n, k ≤ b → prefixSum c k ≤ prefixSum (conjugate (n := n) r) k)) := by
  sorry

end OMA.S_arxiv_2012_02617
