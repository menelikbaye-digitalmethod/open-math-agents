import Mathlib

namespace OMA.S_arxiv_2306_10387

/-- The ground set of the original Boolean lattice in the larger ambient lattice. -/
def Base (n N : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun x => x.val < n

/-- A family contains a k-element antichain for inclusion. -/
def HasAntichain {N : ℕ} (k : ℕ) (F : Finset (Finset (Fin N))) : Prop :=
  ∃ H : Finset (Finset (Fin N)), H ⊆ F ∧ H.card = k ∧
    ∀ A ∈ H, ∀ B ∈ H, A ≠ B → ¬ A ⊆ B

/-- External saturation for the k-antichain, as in Definition 1.8.
The tested face consists of the sets between A and A ∪ Base n N. -/
def External {N : ℕ} (n k : ℕ) (F : Finset (Finset (Fin N))) : Prop :=
  ∃ A : Finset (Fin N), Disjoint A (Base n N) ∧ ¬ HasAntichain k F ∧
    (∀ X : Finset (Fin N), A ⊆ X → X ⊆ A ∪ Base n N → X ∉ F →
      HasAntichain k (insert X F)) ∧
    ∀ X ∈ F, ∀ Y ∈ F, X ∩ Base n N = Y ∩ Base n N → X = Y

/-- Proposition 1.10 of Projective and External Saturation Problem for Posets
(arXiv:2306.10387), with its claimed minimum of k - 1 for every n and k ≥ 2.
The unrestricted claim is false because the whole tested face can be antichain-free. -/
theorem main : ∀ n k : ℕ, 2 ≤ k →
    (∃ N, n ≤ N ∧ ∃ F : Finset (Finset (Fin N)), External n k F ∧ F.card = k - 1) ∧
    ∀ N, n ≤ N → ∀ F : Finset (Finset (Fin N)), External n k F → k - 1 ≤ F.card := by
  sorry

end OMA.S_arxiv_2306_10387
