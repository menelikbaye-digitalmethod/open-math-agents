import Mathlib

/-! Source: https://mathoverflow.net/questions/126439 -/

namespace OMA.S_mo_126439

open SimpleGraph

/-- The presence of a vertex lying in two triangles cannot improve a uniform
clique bound for graph powers. Every clique of every power of an arbitrary
graph of maximum degree at most d is retained in a graph satisfying the
triangle condition and the same degree bound, for d at least three.
A clique in the k-th power consists of vertices joined pairwise by walks
of length at most k in the original graph. -/
theorem main :
    ∀ (V : Type) [Finite V] (G : SimpleGraph V) (d : ℕ),
      3 ≤ d → (∀ v, (G.neighborSet v).ncard ≤ d) →
      ∃ H : SimpleGraph (V ⊕ Fin 4),
        (∀ v, (H.neighborSet v).ncard ≤ d) ∧
        (∃ a b c e : V ⊕ Fin 4, c ≠ e ∧
          H.Adj a b ∧ H.Adj a c ∧ H.Adj b c ∧ H.Adj a e ∧ H.Adj b e) ∧
        ∀ (k : ℕ) (C : Finset V),
          (∀ u ∈ C, ∀ v ∈ C, u ≠ v → ∃ w : G.Walk u v, w.length ≤ k) →
          ∃ D : Finset (V ⊕ Fin 4), D.card = C.card ∧
            ∀ u ∈ D, ∀ v ∈ D, u ≠ v → ∃ w : H.Walk u v, w.length ≤ k := by sorry

end OMA.S_mo_126439
