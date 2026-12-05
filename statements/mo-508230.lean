import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Dense farthest-point orbits on a convex surface

Source: Nandakumar R, https://mathoverflow.net/questions/508230 (CC BY-SA 4.0).
The last question in Question 2 asks for a dense orbit. Distances along the surface are infima of lengths of continuous paths contained in its boundary. A tie permits any maximizing point.
-/

namespace OMA.S_mo_508230

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def surfaceDistance (K : Set Space) (x y : Space) : ENNReal :=
  sInf {L | ∃ γ : ℝ → Space, ContinuousOn γ (Set.Icc 0 1) ∧
    γ 0 = x ∧ γ 1 = y ∧ Set.MapsTo γ (Set.Icc 0 1) (frontier K) ∧
    eVariationOn γ (Set.Icc 0 1) = L}

theorem main : ∃ K : Set Space, IsCompact K ∧ Convex ℝ K ∧
    (interior K).Nonempty ∧ ∃ orbit : ℕ → frontier K,
    DenseRange orbit ∧ ∀ (n : ℕ) (z : frontier K),
      surfaceDistance K (orbit n) z ≤ surfaceDistance K (orbit n) (orbit (n + 1)) := by
  sorry

end OMA.S_mo_508230
