import Mathlib

namespace OMA.S_arxiv_2101_08619

/--
A signed homomorphism is represented by a vertex map and a switching
function. In either target the negative edges join vertices with equal
matching index. In the bipartite target edges must also cross the two parts.
-/
def MapsToMatching {V : Type} (G : SimpleGraph V) (negative : V → V → Bool)
    (k : ℕ) (bipartiteTarget : Bool) : Prop :=
  ∃ (f : V → Bool × Fin k) (flip : V → Bool),
    ∀ u v, G.Adj u v →
      (if bipartiteTarget then (f u).1 ≠ (f v).1 else f u ≠ f v) ∧
      xor (xor (flip u) (negative u v)) (flip v) = decide ((f u).2 = (f v).2)

/--
Reza Naserasr, Riste Škrekovski, Zhouningxin Wang, and Rongxing Xu,
*Mapping sparse signed graphs to (K₂ₖ, M)*, arXiv:2101.08619v1,
Theorem 2.4 (https://arxiv.org/abs/2101.08619).

A signed bipartite graph has a homomorphism to the signed complete bipartite
graph Kₖ,ₖ exactly when it has one to the signed complete graph K₂ₖ, with
a perfect matching as the set of negative edges in both targets.
-/
theorem main : ∀ (V : Type) (G : SimpleGraph V) (negative : V → V → Bool) (k : ℕ),
    (∃ side : V → Bool, ∀ u v, G.Adj u v → side u ≠ side v) →
    (MapsToMatching G negative k true ↔ MapsToMatching G negative k false) :=
  by sorry

end OMA.S_arxiv_2101_08619
