import Mathlib

/-!
# The weakest topology that makes arclength continuous

Source: https://mathoverflow.net/questions/221415
Credit: @harryxo

What is the weakest topology on curves in the plane that makes arclength continuous?
The source also observes that curves of the same length belong to the same open sets.

Formalization notes:
* Curves are continuous parametrizations on the unit interval with values in the
  Euclidean plane. Any nondegenerate compact parameter interval can be rescaled to
  the unit interval, preserving arclength.
* Arclength is the supremum of the sums of distances along ordered partitions,
  represented by `eVariationOn`. Extended nonnegative reals allow curves of
  infinite length and carry the standard order topology. On rectifiable curves
  this is the usual topology of finite nonnegative lengths.
* The proposed topology is the pullback along arclength. The first clause states
  that it is the coarsest admissible topology, which means greatest in Mathlib's
  order on topological spaces. The second describes its open sets. The third
  identifies when two curves have the same neighborhoods.
-/

namespace OMA.S_mo_221415

open Set
open scoped ENNReal

abbrev Curve := C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2))

noncomputable def arclength (γ : Curve) : ℝ≥0∞ :=
  eVariationOn (fun t => γ t) univ

noncomputable def lengthTopology : TopologicalSpace Curve :=
  TopologicalSpace.induced arclength inferInstance

theorem main :
    IsGreatest {τ : TopologicalSpace Curve | @Continuous Curve ℝ≥0∞ τ _ arclength}
      lengthTopology ∧
    (∀ U : Set Curve, @IsOpen Curve lengthTopology U ↔
      ∃ V : Set ℝ≥0∞, IsOpen V ∧ arclength ⁻¹' V = U) ∧
    (∀ γ δ : Curve, @Inseparable Curve lengthTopology γ δ ↔ arclength γ = arclength δ) := by
  sorry

end OMA.S_mo_221415
