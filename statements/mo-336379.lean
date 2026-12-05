import Mathlib

/-!
# Bayesian Networks and Polytree

The source question is https://mathoverflow.net/questions/336379.
We formalize the structural issue: acyclicity of a directed network does not
imply that its underlying undirected skeleton is acyclic.  The four vertices
are the non-degenerate diamond BN `0 → 1`, `0 → 2`, `1 → 3`, `2 → 3`.
-/
namespace OMA.S_mo_336379

/-- An edge of the directed network is present in either direction. -/
def underlying (R : Fin 4 → Fin 4 → Prop) (i j : Fin 4) : Prop :=
  R i j ∨ R j i

/-- The false universal assertion that every edge-increasing DAG has no
undirected 4-cycle (and hence that every BN is a polytree). -/
theorem main :
    ∀ R : Fin 4 → Fin 4 → Prop,
      (∀ i j, R i j → i.val < j.val) →
      ¬ (underlying R 0 1 ∧ underlying R 1 3 ∧
         underlying R 3 2 ∧ underlying R 2 0) := by
  sorry

end OMA.S_mo_336379
