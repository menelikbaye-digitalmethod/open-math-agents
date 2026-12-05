import Mathlib

/-!
# Boundary value of Sobolev functions in H_0^1(D) ∩ C(D)

Source: https://mathoverflow.net/questions/475420

Question: Let `D` be a regular domain in `ℝ²`. Suppose that `u ∈ H₀¹(D) ∩ C(D)`.
Does this imply `u ∈ C(closure D)` and `u|_{∂D} = 0`?

Answer formalized here: No. On the open unit disk `D = B(0, 1) ⊂ ℝ²` (a bounded smooth
regular domain), there exists a smooth function `u : ℝ² → ℝ` on `D` (`ContDiffOn ℝ ∞ u D`,
hence continuous on `D`) belonging to `H₀¹(D)` (that is, `u ∈ L²(D)`, `∇u ∈ L²(D)`, and `u`
is the `H¹(D)`-limit of a sequence `s_N ∈ C_c^∞(D)`) such that `u` admits no continuous
extension to `closure D`.
-/

namespace OMA.S_mo_475420

open MeasureTheory Metric
open scoped ContDiff

/-- The two-dimensional Euclidean space `ℝ²`. -/
abbrev E : Type := EuclideanSpace ℝ (Fin 2)

/-- The open unit disk `B(0, 1) ⊂ ℝ²`, a bounded smooth regular domain. -/
def unitDisk : Set E :=
  ball (0 : E) 1

/-- There exists a function `u ∈ H₀¹(unitDisk) ∩ C^∞(unitDisk)` (approximated in `H¹` norm by
smooth compactly supported functions in `unitDisk`) that has no continuous extension to
`closure unitDisk`. -/
theorem main :
    ∃ u : E → ℝ,
      ContDiffOn ℝ ∞ u unitDisk ∧
      MemLp u 2 (volume.restrict unitDisk) ∧
      MemLp (fderiv ℝ u) 2 (volume.restrict unitDisk) ∧
      (∃ s : ℕ → E → ℝ,
        (∀ N, ContDiff ℝ ∞ (s N) ∧ HasCompactSupport (s N) ∧ tsupport (s N) ⊆ unitDisk) ∧
        Filter.Tendsto
          (fun N =>
            ∫ x in unitDisk, (s N x - u x) ^ 2 + ‖fderiv ℝ (s N) x - fderiv ℝ u x‖ ^ 2)
          Filter.atTop (nhds 0)) ∧
      ¬ ∃ v : E → ℝ, ContinuousOn v (closure unitDisk) ∧ Set.EqOn v u unitDisk := by
  sorry

end OMA.S_mo_475420
