import Mathlib

/-!
# Determined labels and graph reconstruction

Source: https://mathoverflow.net/questions/385740
Credit: @jaredwilder

READING CHOICES
- The source asks which number k of consistently labeled vertices suffices for
  reconstruction from a deck of vertex-deleted graphs.
- A comment by Brendan McKay gives the explicit assertion that k = n - 2 suffices,
  and the asker agrees this case is easy. This is the sharpest precise positive
  claim actually asserted in the source's discussion.
- Graphs are finite undirected simple graphs on Fin n, n >= 3.
- The first n-2 vertices carry known immutable labels across the entire deck.
- A bijection sigma matches deleted vertices; if a labeled vertex is removed,
  the matching deleted vertex must have the same label.
- Each matching card admits a graph isomorphism fixing every labeled vertex
  that remains; the unlabeled vertices may be permuted per card.
- Reconstruction means a global graph isomorphism fixing all n-2 known labels.
- The full open Kelly-Ulam conjecture (k=0) is not asserted.
-/

namespace OMA.S_mo_385740

def deleted {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    SimpleGraph {x : Fin n // x ≠ v} :=
  G.induce {x : Fin n | x ≠ v}

def SameLabeledDeck {n : ℕ} (k : ℕ)
    (G H : SimpleGraph (Fin n)) : Prop :=
  ∃ σ : Fin n ≃ Fin n,
    (∀ v : Fin n, v.val < k → σ v = v) ∧
    (∀ v : Fin n, ∃ e : deleted G v ≃g deleted H (σ v),
      ∀ x : {x : Fin n // x ≠ v}, x.val.val < k → (e x).val = x.val)

theorem main :
    ∀ (n : ℕ), 3 ≤ n → ∀ G H : SimpleGraph (Fin n),
      SameLabeledDeck (n - 2) G H →
        ∃ e : G ≃g H, ∀ v : Fin n, v.val < n - 2 → e v = v := by
  sorry

end OMA.S_mo_385740
