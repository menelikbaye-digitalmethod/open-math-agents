import Mathlib

namespace OMA.S_mo_333608

open SimpleGraph

private abbrev PrismVertex (n : ℕ) := Fin n ⊕ Fin n

private def rungs {n : ℕ} (σ : Equiv.Perm (Fin n)) : Set (Sym2 (PrismVertex n)) :=
  {e | ∃ i : Fin n, e = s(Sum.inl i, Sum.inr (σ i))}

private def prism {n : ℕ} (σ : Equiv.Perm (Fin n)) : SimpleGraph (PrismVertex n) :=
  ((cycleGraph n).sum (cycleGraph n)) ⊔ fromEdgeSet (rungs σ)

private def ExtendsToFulkersonCover {V : Type} (G : SimpleGraph V) (rungEdges : Set (Sym2 V)) :
    Prop :=
  ∃ M : Fin 6 → G.Subgraph,
    (∀ i, (M i).IsPerfectMatching) ∧
    (M 0).edgeSet = rungEdges ∧
    ∀ e ∈ G.edgeSet, {i : Fin 6 | e ∈ (M i).edgeSet}.ncard = 2

/-- MathOverflow 333608 (https://mathoverflow.net/questions/333608/), Main Question 1.
The matching between two disjoint circuits of equal length extends to
six perfect matchings that cover every edge of the prism twice. The two
circuits have their own labels, so the rungs are given by an arbitrary
permutation. -/
theorem main :
    ∀ (n : ℕ), 3 ≤ n → ∀ σ : Equiv.Perm (Fin n),
      ExtendsToFulkersonCover (prism σ) (rungs σ) := by
  sorry

end OMA.S_mo_333608
