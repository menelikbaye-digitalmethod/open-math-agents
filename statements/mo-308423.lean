import Mathlib

/-!
# Disjoint trees and tests on equal-size terminal subsets

Source: https://mathoverflow.net/questions/308423

Concrete existence question in (I). The terminal sets need not have equal size.
A tree on a vertex set `U` is a tree subgraph of the induced graph on `U`,
with all vertices of `U` as its vertex set.
-/

namespace OMA.S_mo_308423

noncomputable def independent {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) : Prop :=
  ∃ (U V : Finset (Fin n)), A ⊆ U ∧ B ⊆ V ∧ Disjoint U V ∧
    (∃ T : SimpleGraph {u // u ∈ U}, T ≤ G.induce (↑U : Set (Fin n)) ∧ T.IsTree) ∧
    (∃ T : SimpleGraph {v // v ∈ V}, T ≤ G.induce (↑V : Set (Fin n)) ∧ T.IsTree)

theorem main : ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)),
    Disjoint A B ∧ ¬ independent G A B ∧
    ∀ A' ⊆ A, ∀ B' ⊆ B, A'.card = B'.card → independent G A' B' := by
  sorry

end OMA.S_mo_308423
