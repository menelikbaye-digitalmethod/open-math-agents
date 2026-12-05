import Mathlib

/-!
# Degrees along a dominating K_t-model

Source: https://arxiv.org/abs/2405.14299, Lemma 4 and Corollary 5 (Freddie Illingworth and
David R. Wood, "Dominating K_t-Models")

A dominating K_t-model in a graph G is a sequence (T_1, …, T_t) of pairwise disjoint non-empty
connected vertex sets such that for i < j every vertex of T_j has a neighbour in T_i.
* (Lemma 4) If G has a dominating K_t-model, then G has a path v_1, …, v_t with
  deg(v_t) ≥ t - 1 and deg(v_i) ≥ i for 1 ≤ i ≤ t - 1.
* (Corollary 5) A graph of maximum degree Δ has no dominating K_{Δ+2}-model.
Indices below are 0-based: v i is the paper's v_{i+1}.
-/

namespace OMA.S_arxiv_2405_14299

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ (t : ℕ) (T : Fin t → Set V), 1 ≤ t →
      (∀ i, (T i).Nonempty) → (∀ i j, i ≠ j → Disjoint (T i) (T j)) →
      (∀ i, (G.induce (T i)).Connected) →
      (∀ i j : Fin t, i < j → ∀ w ∈ T j, ∃ u ∈ T i, G.Adj w u) →
      ∃ v : Fin t → V, Function.Injective v ∧
        (∀ i j : Fin t, j.val = i.val + 1 → G.Adj (v i) (v j)) ∧
        (∀ i : Fin t, i.val + 1 = t → t - 1 ≤ G.degree (v i)) ∧
        (∀ i : Fin t, i.val + 1 < t → i.val + 1 ≤ G.degree (v i))) ∧
    (∀ Δ : ℕ, (∀ x, G.degree x ≤ Δ) →
      ¬ ∃ T : Fin (Δ + 2) → Set V, (∀ i, (T i).Nonempty) ∧
        (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧ (∀ i, (G.induce (T i)).Connected) ∧
        (∀ i j : Fin (Δ + 2), i < j → ∀ w ∈ T j, ∃ u ∈ T i, G.Adj w u)) := by
  sorry

end OMA.S_arxiv_2405_14299
