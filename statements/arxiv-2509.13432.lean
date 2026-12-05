import Mathlib

/-! Vance Faber, *Spanning Factorizations in Vertex-Transitive Digraphs of
Degree 2*, arXiv:2509.13432v2, Problem 6.6. -/

namespace OMA.S_arxiv_2509_13432

/-- A directed graph is vertex-transitive if an automorphism sends any
prescribed vertex to any other. -/
def vertexTransitive {n : ℕ} (edge : Fin n → Fin n → Prop) : Prop :=
  ∀ x y, ∃ σ : Equiv.Perm (Fin n), σ x = y ∧
    ∀ u v, edge (σ u) (σ v) ↔ edge u v

/-- A word in the two factors acts on a vertex from right to left. -/
def endpoint {n : ℕ} (F : Fin 2 → Equiv.Perm (Fin n))
    (w : List (Fin 2)) (v : Fin n) : Fin n :=
  w.foldr (fun i u => F i u) v

/-- Problem 6.6 asks whether every vertex-transitive digraph of out-degree
two admits some 1-factorization with a sharply transitive set of words that
includes the empty word and both one-letter words. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∀ edge : Fin n → Fin n → Prop,
      (∀ v, ¬ edge v v) →
      (∀ x y, Relation.ReflTransGen edge x y) →
      vertexTransitive edge →
      (∀ v, {u | edge v u}.ncard = 2) →
      ∃ F : Fin 2 → Equiv.Perm (Fin n),
        (∀ v i, edge v (F i v)) ∧
        (∀ v u, edge v u → ∃! i, F i v = u) ∧
        ∃ W : Finset (List (Fin 2)),
          [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
          ∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u := by
  sorry

end OMA.S_arxiv_2509_13432
