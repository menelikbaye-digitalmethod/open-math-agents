import Mathlib

/-!
# Abstract chromatic number for non-induced forbidden graphs

Leonardo N. Coregliano, *On the abstract chromatic number and its computability for
finitely axiomatizable theories*, Proposition 8.1.
https://arxiv.org/abs/2009.04606

For a family of finite graphs, consider the theory excluding all non-induced copies of
members of the family. The abstract chromatic number of its axiom-adding interpretation
is the infimum of their usual chromatic numbers, bounded below by one.
-/

namespace OMA.S_arxiv_2009_04606

open scoped ENat SimpleGraph

abbrev FiniteGraph := Σ n : ℕ, SimpleGraph (Fin n)

def admissible (F : Set FiniteGraph) (r : ℕ) : Prop :=
  ∀ n, ∃ G : SimpleGraph (Fin n),
    SimpleGraph.turanGraph n r ⊑ G ∧ ∀ H ∈ F, ¬ (H.2 ⊑ G)

noncomputable def abstractChromatic (F : Set FiniteGraph) : ℕ∞ :=
  sSup {r : ℕ∞ | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧ admissible F k} + 1

theorem main : ∀ F : Set FiniteGraph,
    abstractChromatic F = max (sInf ((fun G : FiniteGraph => G.2.chromaticNumber) '' F)) 1 := by
  sorry

end OMA.S_arxiv_2009_04606
