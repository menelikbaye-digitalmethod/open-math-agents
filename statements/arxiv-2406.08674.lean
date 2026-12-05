import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

namespace OMA.S_arxiv_2406_08674

-- The internal edges are a multiset so that parallel edges count with multiplicity.
def internalDegree {V : Type*} [DecidableEq V] (edges : Multiset (V × V)) (v : V) : ℕ :=
  ((edges.map Prod.fst) + (edges.map Prod.snd)).count v

-- Contreras Hip and Gwynne, arXiv:2406.08674, curvature sum in the proof of
-- Proposition 6.2, before substituting the planar edge count.
theorem main : ∀ {V : Type*} [Fintype V] [DecidableEq V]
    (internalEdges : Multiset (V × V)) (externalDegree : V → ℕ),
    (∑ v, (Real.pi / 3) * (6 - ((externalDegree v + internalDegree internalEdges v : ℕ) : ℝ))) =
      (Real.pi / 3) *
        (6 * (Fintype.card V : ℝ) - 2 * (internalEdges.card : ℝ) -
          ∑ v, (externalDegree v : ℝ)) := by
  sorry

end OMA.S_arxiv_2406_08674
