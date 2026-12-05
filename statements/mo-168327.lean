import Mathlib

/-!
# Mean total length of non-crossing graphs

Source: https://mathoverflow.net/questions/168327/mean-length-of-the-non-crossing-graphs-on-n-points
Credit: @schure1

The conjecture asks for a bound on the mean total Euclidean edge length, uniform
over all point configurations in the unit square. The average is over all
non-crossing edge sets on a fixed configuration, each with equal weight.
-/

open scoped BigOperators

namespace OMA.S_mo_168327

abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- A segment is determined by its geometric trace. Opposite orientations and
repeated points in the indexing do not create additional edges. -/
noncomputable def availableEdges {n : ℕ} (x : Fin n → Point) : Finset (Set Point) := by
  classical
  exact (Finset.univ.filter (fun ij : Fin n × Fin n => x ij.1 ≠ x ij.2)).image
    (fun ij => segment ℝ (x ij.1) (x ij.2))

def endpoints {n : ℕ} (x : Fin n → Point) (s : Set Point) : Set Point :=
  {p | ∃ i j : Fin n, x i ≠ x j ∧ segment ℝ (x i) (x j) = s ∧ (p = x i ∨ p = x j)}

noncomputable def noncrossingGraphs {n : ℕ} (x : Fin n → Point) :
    Finset (Finset (Set Point)) := by
  classical
  exact (availableEdges x).powerset.filter fun G =>
    ∀ s ∈ G, ∀ t ∈ G, s ≠ t → s ∩ t ⊆ endpoints x s ∩ endpoints x t

noncomputable def meanTotalLength {n : ℕ} (x : Fin n → Point) : ℝ :=
  let graphs := noncrossingGraphs x
  (∑ G ∈ graphs, ∑ s ∈ G, Metric.diam s) / (graphs.card : ℝ)

theorem main : ∃ C : ℝ, ∀ (n : ℕ) (x : Fin n → Point),
    (∀ i j, x i j ∈ Set.Icc (0 : ℝ) 1) → meanTotalLength x ≤ C := by
  sorry

end OMA.S_mo_168327
