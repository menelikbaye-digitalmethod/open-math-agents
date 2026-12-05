import Mathlib

namespace OMA.S_arxiv_2207_01448

/-- The three support conditions of Theorem 1, using zero-based term indices. -/
def Candidate (a : ℕ → ℕ) (i k : ℕ) : Prop :=
  2 ≤ i ∧
    (∃ b, k.testBit b = true ∧ (a (i - 1)).testBit b = true) ∧
    (∀ b, k.testBit b = true → (a (i - 2)).testBit b = false) ∧
    (∃ b, k.testBit b = true ∧ (a (i - 1)).testBit b = false)

/-- The greedy characterization of the binary Enots Wolley sequence. -/
def IsBinaryEnotsWolley (a : ℕ → ℕ) : Prop :=
  a 0 = 3 ∧ a 1 = 5 ∧ Function.Injective a ∧ (∀ i, 0 < a i) ∧
    (∀ i, 2 ≤ i → Candidate a i (a i)) ∧
    ∀ i k, Candidate a i k → (∀ j < i, a j ≠ k) → a i ≤ k

/--
Nathan Nichols, *The Binary Enots Wolley Sequence*, arXiv:2207.01448v2,
Theorem 3 (https://arxiv.org/abs/2207.01448).

If an integer of binary weight at least two is a candidate at at least
as many distinct positions as its value, it occurs in the sequence.
The weight condition already follows from candidacy at any position.
-/
theorem main : ∀ (a : ℕ → ℕ), IsBinaryEnotsWolley a →
    ∀ (k : ℕ), 0 < k → ∀ S : Finset ℕ, k ≤ S.card →
      (∀ i ∈ S, Candidate a i k) → ∃ i, a i = k := by sorry

end OMA.S_arxiv_2207_01448
