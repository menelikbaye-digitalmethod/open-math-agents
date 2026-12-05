import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Basic

/-!
# The largest cut count in a balanced subdivision of a hypercube

Martin Janecke's conjecture in OEIS A263207 (December 2015).
Each coordinate has `c i` cuts, giving `c i + 1` pieces in that direction
and `c i - 1` interior pieces. Balance means half the pieces are interior.

Source: https://oeis.org/A263207
Conjecture and construction: https://prlbr.de/2015/hypercube-cutting-supremum-proof-attempt/
-/

namespace OMA.S_oeis_a263207

/-- A204321 with index zero denoting the first term. -/
def cutSeq : ℕ → ℕ
  | 0 => 4
  | k + 1 => cutSeq k * (cutSeq k - 1)

/-- A balanced subdivision with its first `n` cut counts in increasing order,
allowing equal counts. Entries at indices at least `n` are unused. -/
def Balanced (n : ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ i < n, 1 < c i) ∧ (∀ i, i + 1 < n → c i ≤ c (i + 1)) ∧
    (∏ i ∈ Finset.range n, (c i + 1)) = 2 * ∏ i ∈ Finset.range n, (c i - 1)

/-- In dimension `k+1`, take the first `k` terms of A204321, then the
next term minus one. -/
def greedyCuts (k i : ℕ) : ℕ := if i = k then cutSeq i - 1 else cutSeq i

/-- The prescribed subdivision attains the largest possible final cut count. -/
theorem main : ∀ k : ℕ, Balanced (k + 1) (greedyCuts k) ∧
    ∀ c : ℕ → ℕ, Balanced (k + 1) c → c k ≤ cutSeq k - 1 := by
  sorry

end OMA.S_oeis_a263207
