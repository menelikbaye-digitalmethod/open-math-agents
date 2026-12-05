import Mathlib
/-! # Isomorphism problem on the class of induced subgraphs of a hypercube
https://mathoverflow.net/questions/207638

Reduction from graph isomorphism. Cube coordinates are four tagged copies of the input
vertices. The output list consists of the vertex singletons, three private pairs per
vertex, and one pair per edge. Thus the construction is polynomial in the input order.
-/
namespace OMA.S_mo_207638
abbrev C (n : ℕ) := Fin n × Fin 4
def enc {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (C n)) : Prop :=
 (∃ i, s = {(i,0)}) ∨ (∃ (i : Fin n) (j : Fin 4), j ≠ 0 ∧ s = {(i,0),(i,j)}) ∨ (∃ i j, G.Adj i j ∧ s = {(i,0),(j,0)})
abbrev Out {n : ℕ} (G : SimpleGraph (Fin n)) := {s // enc G s}
def near {n : ℕ} (a b : Finset (C n)) : Prop :=
 (a ⊆ b ∧ b.card = a.card + 1) ∨ (b ⊆ a ∧ a.card = b.card + 1)
theorem main : ∀ (n : ℕ) (G H : SimpleGraph (Fin n)), Nonempty (G ≃g H) ↔ ∃ f : Out G ≃ Out H, ∀ a b, near a.val b.val ↔ near (f a).val (f b).val := by sorry
end OMA.S_mo_207638
