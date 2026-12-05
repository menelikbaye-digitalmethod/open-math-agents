import Mathlib

/-!
# Extremal lattices and unrestricted sphere packings in dimension 48

Felipe Gonçalves and Guilherme Vedana, *Sphere Packings in Euclidean Space
with Forbidden Distances*, Conjecture 1, p. 4. The density uses the centered
cubes from §2. Source: https://arxiv.org/abs/2308.03925
-/

namespace OMA.S_arxiv_2308_03925

open Filter MeasureTheory

abbrev Ambient := EuclideanSpace ℝ (Fin 48)

/-- The density is the upper limiting fraction of a centered cube covered by the balls. -/
noncomputable def packingDensity (X : Set Ambient) (r : ℝ) : ℝ :=
  Filter.limsup (fun t : ℝ =>
    let cube : Set Ambient := {x | ∀ i, |x i| ≤ t / 2}
    let packed : Set Ambient := ⋃ x ∈ X, Metric.closedBall x r
    volume.real (packed ∩ cube) / volume.real cube) atTop

/-- In dimension 48 an even unimodular lattice is extremal when its shortest
nonzero vectors have squared Euclidean norm six. -/
def IsExtremal (L : Submodule ℤ Ambient) [DiscreteTopology L] [IsZLattice ℝ L] : Prop :=
  ZLattice.covolume L = 1 ∧
  (∀ v ∈ L, ∃ m : ℤ, ‖v‖ ^ 2 = 2 * (m : ℝ)) ∧
  IsLeast {s : ℝ | ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ ^ 2 = s} 6

/-- Every extremal lattice yields an optimal packing among arbitrary center
sets with a common positive ball radius. -/
theorem main :
    ∀ (L : Submodule ℤ Ambient) [DiscreteTopology L] [IsZLattice ℝ L]
    (_hL : IsExtremal L) (X : Set Ambient) (r : ℝ), 0 < r →
    X.Pairwise (fun x y => 2 * r ≤ dist x y) →
    packingDensity X r ≤ packingDensity (L : Set Ambient) (Real.sqrt 6 / 2) := by
  sorry

end OMA.S_arxiv_2308_03925
