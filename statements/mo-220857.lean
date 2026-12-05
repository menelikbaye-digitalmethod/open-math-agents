import Mathlib

/-!
# Finding closest set of K disjoint hyperspheres to a point in $\mathbb{R}^n$ with uniform radius

Source: https://mathoverflow.net/questions/220857
Credit: @marcusbuffett

We interpret overlap as intersection of the closed balls, including tangency.
At a proposed maximum distance, discard centers farther away and ask whether
the remaining intersection graph has an independent set of size at least K.
-/

namespace OMA.S_mo_220857
open scoped NNReal

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- An edge represents an intersecting pair of closed balls. -/
def conflictGraph {n N : ℕ} (center : Fin N → Euclidean n) (r : ℝ≥0) :
    SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ dist (center i) (center j) ≤ 2 * (r : ℝ)
  symm := ⟨fun i j ⟨hne, hd⟩ => ⟨hne.symm, (dist_comm (center i) (center j)) ▸ hd⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem main :
    ∀ (n N K : ℕ) (center : Fin N → Euclidean n) (p : Euclidean n) (r : ℝ≥0),
    ∀ R : ℝ≥0,
      (∃ T : Finset (Fin N), T.card = K ∧
        (↑T : Set (Fin N)).Pairwise (fun i j =>
          Disjoint (Metric.closedBall (center i) r) (Metric.closedBall (center j) r)) ∧
        T.sup (fun i => nndist (center i) p) ≤ R) ↔
      ∃ U : Finset (Fin N),
        K ≤ U.card ∧ (conflictGraph center r).IsIndepSet (↑U : Set (Fin N)) ∧
        U ⊆ Finset.univ.filter (fun i => nndist (center i) p ≤ R) := by
  sorry

end OMA.S_mo_220857
