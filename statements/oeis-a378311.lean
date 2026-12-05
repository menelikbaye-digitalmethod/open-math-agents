import Mathlib

/-!
# Cyclic edge cuts in the n-prism graph vs the n-Moebius ladder graph (OEIS A378311)

Source: https://oeis.org/A378311

Claim: for n ≥ 3, a(n) = A378312(n) + 1, where a(n) counts cyclic edge cuts of the n-prism
graph and A378312(n) counts cyclic edge cuts of the n-Moebius ladder graph.
Conventions: following MathWorld (Cyclic Edge Cut), a cyclic edge cut of G is an edge subset
F ⊆ G.edgeSet such that at least two connected components of G.deleteEdges F contain a cycle.
The n-prism graph has vertex set ZMod n × Fin 2, and the n-Moebius ladder has vertex set
ZMod (2n) with i ~ i ± 1 and i ~ i + n.
Not stated here: the generating function given by Andrew Howroyd.
-/

namespace OMA.S_oeis_a378311

/-- Number of cyclic edge cuts of a graph: edge subsets whose removal leaves at least two
connected components containing a cycle. -/
noncomputable def cyclicCutCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧
    2 ≤ {C : (G.deleteEdges F).ConnectedComponent |
      ¬ ((G.deleteEdges F).induce C.supp).IsAcyclic}.ncard}.ncard

/-- The n-Moebius ladder graph on ZMod (2n). -/
def moebius (n : ℕ) : SimpleGraph (ZMod (2 * n)) :=
  SimpleGraph.fromRel (fun a b => b = a + 1 ∨ b = a + (n : ZMod (2 * n)))

/-- The n-prism graph on ZMod n × Fin 2. -/
def prism (n : ℕ) : SimpleGraph (ZMod n × Fin 2) :=
  SimpleGraph.fromRel (fun a b => (b.2 = a.2 ∧ b.1 = a.1 + 1) ∨ (b.1 = a.1 ∧ b.2 ≠ a.2))

theorem main : ∀ n : ℕ, 3 ≤ n → cyclicCutCount (prism n) = cyclicCutCount (moebius n) + 1 := by
  sorry

end OMA.S_oeis_a378311
