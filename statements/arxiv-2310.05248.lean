import Mathlib

/-!
# A Hall-type condition for path covers in bipartite graphs

Source: https://arxiv.org/html/2310.05248, Conjecture 1.

The two sides are the left and right injections into a sum. The deficiency
is the maximum over subsets S of the left side of the cardinality of S
minus the number of right-side vertices with at least two neighbors in S.
Truncated subtraction gives the same maximum since the empty set gives zero.
-/

namespace OMA.S_arxiv_2310_05248

noncomputable def deficiency {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n)) : ℕ :=
  Finset.univ.sup fun S : Finset (Fin m) =>
    S.card - Nat.card {y : Fin n // ∃ a ∈ S, ∃ b ∈ S,
      a ≠ b ∧ G.Adj (Sum.inl a) (Sum.inr y) ∧ G.Adj (Sum.inl b) (Sum.inr y)}

theorem main :
    ∀ (m n : ℕ) (G : SimpleGraph (Fin m ⊕ Fin n)),
      (∀ a b : Fin m, ¬ G.Adj (Sum.inl a) (Sum.inl b)) →
      (∀ a b : Fin n, ¬ G.Adj (Sum.inr a) (Sum.inr b)) →
      ∃ (k : ℕ) (start finish : Fin k → Fin m ⊕ Fin n)
        (paths : ∀ i, G.Path (start i) (finish i)),
        k ≤ deficiency G ∧
        (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
        ∀ x : Fin m, ∃ i, Sum.inl x ∈ (paths i).val.support := by
  sorry

end OMA.S_arxiv_2310_05248
