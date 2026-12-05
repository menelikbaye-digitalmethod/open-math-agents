import Mathlib

/-!
# The graph polynomial criterion for list coloring

Xiaoxue Hu, Jiangxu Kong, and Yiqiao Wang, *D-coloring of planar graphs*,
Lemma 2.2 (Alon).
https://arxiv.org/abs/2607.14837

For each edge of an ordered graph, its graph polynomial has a factor
given by the earlier variable minus the later variable. A nonzero
monomial coefficient guarantees a proper list coloring when each list
has more entries than the exponent of its corresponding variable.
-/

namespace OMA.S_arxiv_2607_14837

open MvPolynomial

noncomputable def orderedEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2

noncomputable def graphPolynomial {n : ℕ} (G : SimpleGraph (Fin n)) :
    MvPolynomial (Fin n) ℚ :=
  ∏ e ∈ orderedEdges G, (X e.1 - X e.2)

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (t : Fin n →₀ ℕ),
    (graphPolynomial G).coeff t ≠ 0 →
    ∀ (C : Type) (L : Fin n → Finset C), (∀ i, t i + 1 ≤ (L i).card) →
    ∃ c : G.Coloring C, ∀ i, c i ∈ L i := by
  sorry

end OMA.S_arxiv_2607_14837
