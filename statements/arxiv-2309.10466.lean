import Mathlib

/-!
# A homotopy equivalence that changes homology with weak local coefficients

Léonard Guetta and Georges Maltsiniotis, *Homologie polygraphique des systèmes
locaux*, Remarque 1.7.
https://arxiv.org/abs/2309.10466

The inclusion of vertex 1 in the nerve of 0 → 1 realizes to a homotopy
equivalence. The weak local system has restriction 0 → ℤ on the only
nondegenerate edge. By the normalized boundary formula in Section 1.3,
the point has zero H₀ and the interval has H₀ isomorphic to ℤ.
-/

namespace OMA.S_arxiv_2309_10466

open ContinuousMap

def edgeRestriction : PUnit →ₗ[ℤ] ℤ := 0

def edgeBoundary : PUnit →ₗ[ℤ] (ℤ × PUnit) :=
  (-edgeRestriction).prod LinearMap.id

abbrev IntervalH0 := (ℤ × PUnit) ⧸ edgeBoundary.range

def inducedH0 : PUnit →ₗ[ℤ] IntervalH0 :=
  edgeBoundary.range.mkQ.comp (LinearMap.inr ℤ ℤ PUnit)

theorem main :
    (∃ e : ContinuousMap.HomotopyEquiv PUnit unitInterval, ∀ x, e x = 1) ∧
    Nonempty (IntervalH0 ≃ₗ[ℤ] ℤ) ∧ ¬ Function.Surjective inducedH0 := by
  sorry

end OMA.S_arxiv_2309_10466
