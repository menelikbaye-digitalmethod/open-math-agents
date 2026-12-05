import OMAStatements.S_mo_375676
import Mathlib

/-!
`C₀(ℝⁿ, ℝ)` embeds isometrically into `C(OnePoint ℝⁿ, ℝ)` (extend by `0` at `∞`). The one-point
compactification is homeomorphic to a sphere, hence compact and second countable, so
`C(OnePoint ℝⁿ, ℝ)` is second countable and so is `C₀(ℝⁿ, ℝ)`. Mathlib's
`Lp.SecondCountableTopology` (separable measure, separable target) then gives the claim.
-/

open MeasureTheory ZeroAtInfty TopologicalSpace Filter

namespace MO375676

variable (n : ℕ)

/-- Extension by zero at infinity. -/
noncomputable def ext (f : C₀(EuclideanSpace ℝ (Fin n), ℝ)) :
    C(OnePoint (EuclideanSpace ℝ (Fin n)), ℝ) :=
  OnePoint.continuousMapMk (f : C(EuclideanSpace ℝ (Fin n), ℝ)) 0
    (by rw [coclosedCompact_eq_cocompact]; exact f.zero_at_infty')

lemma ext_coe (f : C₀(EuclideanSpace ℝ (Fin n), ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    ext n f (x : OnePoint (EuclideanSpace ℝ (Fin n))) = f x := rfl

lemma ext_infty (f : C₀(EuclideanSpace ℝ (Fin n), ℝ)) : ext n f OnePoint.infty = 0 := rfl

lemma ext_sub (f g : C₀(EuclideanSpace ℝ (Fin n), ℝ)) : ext n (f - g) = ext n f - ext n g := by
  ext x
  induction x using OnePoint.rec with
  | infty => simp [ext_infty]
  | coe x => simp [ext_coe]

lemma norm_ext (f : C₀(EuclideanSpace ℝ (Fin n), ℝ)) : ‖ext n f‖ = ‖f‖ := by
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun x => ?_
    induction x using OnePoint.rec with
    | infty => simp [ext_infty]
    | coe x =>
      rw [ext_coe, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF x
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x => ?_
    have := ContinuousMap.norm_coe_le_norm (ext n f) (x : OnePoint (EuclideanSpace ℝ (Fin n)))
    rwa [ext_coe] at this

lemma ext_isometry : Isometry (ext n) :=
  Isometry.of_dist_eq fun f g => by rw [dist_eq_norm, dist_eq_norm, ← ext_sub, norm_ext]

instance : SecondCountableTopology (OnePoint (EuclideanSpace ℝ (Fin n))) :=
  (onePointEquivSphereOfFinrankEq (ι := Fin (n + 1)) (V := EuclideanSpace ℝ (Fin n))
    (by simp)).secondCountableTopology

instance : SecondCountableTopology C₀(EuclideanSpace ℝ (Fin n), ℝ) :=
  (ext_isometry n).isEmbedding.isInducing.secondCountableTopology

end MO375676

theorem OMA.solution : type_of% @OMA.S_mo_375676.main := by
  intro n Ω _
  haveI : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  haveI : SeparableSpace C₀(EuclideanSpace ℝ (Fin n), ℝ) := inferInstance
  haveI : MeasurableSpace.CountablyGenerated (EuclideanSpace ℝ (Fin n)) := inferInstance
  haveI : IsSeparable (volume.restrict Ω) := inferInstance
  haveI : SecondCountableTopology (Lp C₀(EuclideanSpace ℝ (Fin n), ℝ) 1 (volume.restrict Ω)) :=
    Lp.SecondCountableTopology
  infer_instance
