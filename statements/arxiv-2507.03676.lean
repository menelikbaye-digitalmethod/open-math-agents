import Mathlib

/-!
# The extension threshold for bounded-degree spanning graphs

Source: https://arxiv.org/html/2507.03676, Conjecture 9.1.
An embedding here is an injective map preserving edges; extra edges in
the host are allowed. The partial embedding may be any such map on
the subgraph induced by the prescribed vertices.
-/

namespace OMA.S_arxiv_2507_03676

def ExtensionAt (Δ : ℕ) (d : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ η : ℝ, 0 < η ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G H : SimpleGraph (Fin n),
      (∀ v, (d + γ) * n ≤ ((G.neighborSet v).ncard : ℝ)) →
      (∀ v, (H.neighborSet v).ncard ≤ Δ) →
      ∀ (S : Finset (Fin n)) (f : (↑S : Set (Fin n)) ↪ Fin n),
        (S.card : ℝ) ≤ η * n →
        (∀ x y, H.Adj x.val y.val → G.Adj (f x) (f y)) →
        ∃ g : Fin n ↪ Fin n,
          (∀ x y, H.Adj x y → G.Adj (g x) (g y)) ∧ ∀ x, g x.val = f x

theorem main :
    ∀ Δ : ℕ, 0 < Δ → IsLeast {d : ℝ | ExtensionAt Δ d} ((Δ : ℝ) / (Δ + 1)) := by
  sorry

end OMA.S_arxiv_2507_03676
