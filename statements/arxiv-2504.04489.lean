import Mathlib

/-!
# Dominance order via sums of positive parts

Federico Castillo, Damian de la Fuente, Nicolas Libedinsky, and David Plaza,
*Paper BOAT*, Lemma 6.7, equation (6.9).
https://arxiv.org/abs/2504.04489

Two nonincreasing integer tuples of the same length and total are ordered by
dominance exactly when their sums of positive parts are ordered at every
integer shift. Only the first n + 1 entries of each indexed family are used.
-/

namespace OMA.S_arxiv_2504_04489

open scoped BigOperators

def partialSum (a : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, a i

def shiftedPositive (a : ℕ → ℤ) (k : ℕ) (q : ℤ) : ℤ :=
  ∑ i ∈ Finset.range k, max 0 (q + a i)

def decreasingOn (a : ℕ → ℤ) (k : ℕ) : Prop :=
  ∀ i j, i ≤ j → j < k → a j ≤ a i

theorem main : ∀ (n : ℕ) (μ nu : ℕ → ℤ),
    decreasingOn μ (n + 1) → decreasingOn nu (n + 1) →
    partialSum μ (n + 1) = partialSum nu (n + 1) →
    ((∀ k ≤ n + 1, partialSum μ k ≤ partialSum nu k) ↔
      ∀ q : ℤ, shiftedPositive μ (n + 1) q ≤ shiftedPositive nu (n + 1) q) := by
  sorry

end OMA.S_arxiv_2504_04489
